-- Prove2me | Theorems.hex_57.hex_f4.Thm_GL2QFT_Circuits_quadraticRoot_uniform
-- name    : GL2QFT.Circuits.quadraticRoot_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T14:30:11.848837+00:00
-- url     : https://prove2.me/theorems/57f40502-ebc4-5734-8c7e-a83164b1ca69
-- title:
--   Uniform root oracle for $X^2 - X + t$ in $\mathbb{F}_{q^2}$
-- statement:
--   Let $D$ be field data with $q = p^r$, and let $\mathbb{F}_{q^2} = \mathbb{F}_q[Y]/(F)$ be its quadratic extension. For every $t \in \mathbb{F}_q$ the polynomial $X^2 - X + t$ has a root in $\mathbb{F}_{q^2}$. The theorem asserts that a root can be chosen by a function that uniform circuits compute: there is a family of maps
--
--   $$
--   \mathrm{root}_D : \mathbb{F}_q \longrightarrow \mathbb{F}_{q^2}
--   $$
--
--   with the following two properties.
--
--   1. For every $D$ and every $t \in \mathbb{F}_q$,
--
--   $$
--   \mathrm{root}_D(t)^2 - \mathrm{root}_D(t) + t = 0 .
--   $$
--
--   2. For $q > 2$, a uniform family of circuits over $\{H, S, T, X, \mathrm{CNOT}\}$, of size $\mathrm{poly}(\log q, \log(1/\varepsilon))$ and printed in polynomial time from the code of $D$, implements
--
--   $$
--   |t\rangle \ \longmapsto\ |t\rangle\,|\mathrm{root}_D(t)\rangle
--   $$
--
--   to operator-norm error $\varepsilon$, with all ancillas returned to zero.
--
--   The input register is the tagged polynomial-basis register of $t$ (§6.4.1). The output is the same register followed by the two $\mathbb{F}_q$-coordinates of the root in the basis $1, Y$.
--
--   This is the only step of the quadratic branching map $B_\gamma$ of Definition 6.18 that solves an equation: the roots $x, y \in \mathbb{F}_q$ of (151) and $z, z^q \in \mathbb{F}_{q^2}$ of (152) are $\mathrm{root}_D(t)$ and $1 - \mathrm{root}_D(t)$. Which of the two roots is returned is left to the implementation.
--
--   **Formalization Note** The statement asserts the existence of the function `root`, the root equation for all field data, and a uniform implementation of `permMat` of $t \mapsto (t, \mathrm{root}_D(t))$ for $q > 2$. The input code is `tagCode (.inl t)` and the output code is `appendCode` of that code with `fq2Code`.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573v2, §6.5, Definition 6.18, equations (151)–(152), p. 49: the roots x, y in F_q and z, z^q in F_{q^2} of X^2 - X + t. The displayed statement is an intermediate circuit stage, not a statement of the paper: it is the root oracle used in the reduction of GL2QFT.Circuits.branchRootRatio_uniform.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical GL2QFT GL2QFT.Circuits

theorem GL2QFT.Circuits.quadraticRoot_uniform :
  ∃ root : ∀ D : FieldData, D.Fq → D.Fq2,
    (∀ (D : FieldData) (t : D.Fq),
      root D t ^ 2 - root D t + algebraMap D.Fq D.Fq2 t = 0) ∧
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (t : D.Fq) => D.tagCode (.inl t))
      (fun D => appendCode (fun t : D.Fq => D.tagCode (.inl t)) (fq2Code D))
      (fun D => permMat fun t : D.Fq => (t, root D t)) := by sorry
