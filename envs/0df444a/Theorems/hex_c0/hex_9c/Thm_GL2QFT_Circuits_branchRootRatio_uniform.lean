-- Prove2me | Theorems.hex_c0.hex_9c.Thm_GL2QFT_Circuits_branchRootRatio_uniform
-- name    : GL2QFT.Circuits.branchRootRatio_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T13:30:07.424387+00:00
-- url     : https://prove2.me/theorems/c09caac0-c813-5cae-abdb-d322209f76bd
-- title:
--   Uniform in-place root-ratio map for $X^2 - X + t$ over $\mathbb{F}_q$ and $\mathbb{F}_{q^2}$
-- statement:
--   Let $D$ be field data with $q = p^r > 2$, and let $\mathbb{F}_{q^2} = \mathbb{F}_q[Y]/(F)$ be its quadratic extension. For $t \in \mathbb{F}_q$ consider the polynomial $X^2 - X + t$, whose two roots have sum one. Call $t$ *ordinary* if $t \ne 0$ and, when $p$ is odd, $t \ne 1/4$. For ordinary $t$ the two roots are distinct and nonzero. They lie either both in $\mathbb{F}_q$ (the split case) or both in $\mathbb{F}_{q^2} \setminus \mathbb{F}_q$ (the nonsplit case).
--
--   The theorem asserts that there is a family of maps
--
--   $$
--   g_D : \bigl\{(c, t) \in \{0,1\} \times \mathbb{F}_q \ :\ \text{not}\ (p \ne 2 \ \text{and}\ t = 1/4)\bigr\} \ \longrightarrow\ \{\mathrm{sp}, \mathrm{ns}\} \times \mathbb{F}_{q^2}^{\times}
--   $$
--
--   with the following properties for every $D$ with $q > 2$.
--
--   1. $g_D(c, 0) = (c, 1)$, where $c = 0$ is read as $\mathrm{sp}$ and $c = 1$ as $\mathrm{ns}$.
--   2. If $t$ is ordinary and $X^2 - X + t$ has a root in $\mathbb{F}_q$, then $g_D(c, t) = (\mathrm{sp},\ x/(1-x))$ for some root $x \in \mathbb{F}_q$.
--   3. If $t$ is ordinary and $X^2 - X + t$ has no root in $\mathbb{F}_q$, then $g_D(c, t) = (\mathrm{ns},\ z/z^q)$ for some root $z \in \mathbb{F}_{q^2}$.
--   4. $g_D(0, t) \ne g_D(1, t)$ for every $t$ in the domain, so the two values of the selector $c$ give the two root ratios.
--   5. A uniform family of circuits over $\{H, S, T, X, \mathrm{CNOT}\}$, of size $\mathrm{poly}(\log q, \log(1/\varepsilon))$ and printed in polynomial time from the code of $D$, implements
--
--   $$
--   |c\rangle\,|t\rangle \ \longmapsto\ |g_D(c, t)\rangle
--   $$
--
--   to operator-norm error $\varepsilon$, with all ancillas returned to zero.
--
--   The input register is a selector qubit followed by the tagged polynomial-basis register of $t$ (§6.4.1). The output register is the split/nonsplit flag followed by the two $\mathbb{F}_q$-coordinates of the ratio in the basis $1, Y$.
--
--   This map is the classical core of the quadratic branching map $B_\gamma$ of Definition 6.18. After a Hadamard gate on the selector it sends $|t\rangle$ to the equal superposition of the two ratios $x/y$ and $y/x$ of the roots in (151), or of $z/z^q$ and $z^q/z$ in (152).
--
--   **Formalization Note** The order of the two roots is left to the implementation: the statement asserts the existence of $g$ with properties 1–4, which determine the unordered pair $\{g_D(0,t),\, g_D(1,t)\}$. The domain is a subtype of `Bool × D.Fq`, and the codomain is `BranchSrc D`, the valid rows of $B_\gamma$ (ratios in $\mathbb{F}_q^\times$ on the split branch and ratios of norm one on the nonsplit branch). The excluded parameter $t = 1/4$ is the one merged with $t = 0$ by `GL2QFT.Circuits.branchExceptionalMerge_uniform`.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573v2, §6.5, Definition 6.18, equations (151)–(152), p. 49: the ratios x/y, y/x of the roots in F_q and z/z^q, z^q/z of the roots in F_{q^2}. The displayed statement is an intermediate circuit stage, not a statement of the paper: it is the factor G of the factorization B_0 = Z · G · (H ⊗ 1) · π_1 used in the reduction of GL2QFT.Circuits.branchTrivialChar_uniform.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical GL2QFT GL2QFT.Circuits

theorem GL2QFT.Circuits.branchRootRatio_uniform :
  ∃ g : ∀ D : FieldData,
      {p : Bool × D.Fq // ¬ (ringChar D.Fq ≠ 2 ∧ p.2 = (4 : D.Fq)⁻¹)} → BranchSrc D,
    (∀ D : FieldData, 2 < D.q → ∀ m, m.val.2 = 0 → (g D m).val = (m.val.1, 1)) ∧
    (∀ D : FieldData, 2 < D.q → ∀ m, m.val.2 ≠ 0 →
      ((g D m).val.1 = false ∧ ∃ x : D.Fq, x ^ 2 - x + m.val.2 = 0 ∧
          (g D m).val.2 = algebraMap D.Fq D.Fq2 (x / (1 - x))) ∨
      ((g D m).val.1 = true ∧ (¬ ∃ x : D.Fq, x ^ 2 - x + m.val.2 = 0) ∧
          ∃ z : D.Fq2, z ^ 2 - z + algebraMap D.Fq D.Fq2 m.val.2 = 0 ∧
            (g D m).val.2 = z / z ^ D.q)) ∧
    (∀ D : FieldData, 2 < D.q → ∀ m m', m.val.2 = m'.val.2 → m.val.1 ≠ m'.val.1 →
      g D m ≠ g D m') ∧
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (m : {p : Bool × D.Fq // ¬ (ringChar D.Fq ≠ 2 ∧ p.2 = (4 : D.Fq)⁻¹)}) =>
        boolAppCode (fun t : D.Fq => D.tagCode (.inl t)) m.val)
      (fun D (b : BranchSrc D) => boolAppCode (fq2Code D) b.val)
      (fun D => permMat (g D)) := by sorry
