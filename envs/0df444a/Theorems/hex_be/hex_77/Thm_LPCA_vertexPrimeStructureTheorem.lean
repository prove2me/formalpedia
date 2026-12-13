-- Prove2me | Theorems.hex_be.hex_77.Thm_LPCA_vertexPrimeStructureTheorem
-- name    : LPCA.vertexPrimeStructureTheorem
-- status  : Proved
-- author  : @kaiyue
-- created : 2026-12-13T20:07:03.895143+00:00
-- url     : https://prove2.me/theorems/be77547e-546b-5fcc-b5f8-42155758b274
-- title:
--   Theorem 2.5 — structure of vertex-prime local cohomology
-- statement:
--   Let $\Delta$ be a simplicial complex on a finite vertex set $V$, let $\Bbbk$ be a field, and let $\Bbbk[\Delta]=S/I_\Delta$ be its Stanley–Reisner ring, $S=\Bbbk[x_v:v\in V]$. Fix a vertex $i$ and put
--   $$S'=\Bbbk[x_j:j\neq i],\qquad \mathfrak m'=(x_j:j\neq i)\subseteq S',\qquad \mathfrak p_i=(x_j:j\neq i)\subseteq S .$$
--   The deletion $\operatorname{del}_\Delta(i)=\{\sigma\in\Delta:i\notin\sigma\}$ and the link $\operatorname{link}_\Delta(i)=\{\sigma\in\Delta:i\notin\sigma,\ \sigma\cup\{i\}\in\Delta\}$ are regarded as complexes on $V\setminus\{i\}$, with Stanley–Reisner rings over $S'$. Multidegrees in $\mathbb Z^V$ are written $a=(c;b)$ with $c=a_i\in\mathbb Z$ and $b\in\mathbb Z^{V\setminus\{i\}}$.
--
--   **Theorem (structure of vertex-prime local cohomology).** For every $q\ge 0$ there is an isomorphism of $\mathbb Z^V$-graded $S'$-modules
--   $$\Phi:\ H^q_{\mathfrak p_i}\bigl(\Bbbk[\Delta]\bigr)\ \xrightarrow{\ \cong\ }\ H^q_{\mathfrak m'}\bigl(\Bbbk[\operatorname{del}_\Delta(i)]\bigr)\ \oplus\ \Bigl(H^q_{\mathfrak m'}\bigl(\Bbbk[\operatorname{link}_\Delta(i)]\bigr)\otimes_\Bbbk x_i\Bbbk[x_i]\Bigr),$$
--   where the deletion summand sits in $x_i$-degree $0$ and $l\otimes x_i^{c}$ has $x_i$-degree $c\ge 1$. Precisely:
--
--   1. $\Phi$ is $S'$-linear, with $S'$ acting on the target through the two local cohomology modules.
--   2. $\Phi$ maps the degree-$(0;b)$ piece onto $\{(d,0): d\in H^q_{\mathfrak m'}(\Bbbk[\operatorname{del}_\Delta(i)])_b\}$.
--   3. For $n\ge 0$, $\Phi$ maps the degree-$(n+1;b)$ piece onto $\{(0,\ l\otimes x_i^{n+1}): l\in H^q_{\mathfrak m'}(\Bbbk[\operatorname{link}_\Delta(i)])_b\}$.
--   4. Equivalently, in a fixed multidegree,
--   $$H^q_{\mathfrak p_i}\bigl(\Bbbk[\Delta]\bigr)_{(c;b)}\cong\begin{cases}H^q_{\mathfrak m'}\bigl(\Bbbk[\operatorname{del}_\Delta(i)]\bigr)_b, & c=0,\\ H^q_{\mathfrak m'}\bigl(\Bbbk[\operatorname{link}_\Delta(i)]\bigr)_b, & c\ge 1,\\ 0, & c\le -1.\end{cases}$$
--
--   The theorem reduces local cohomology at the vertex prime $\mathfrak p_i$ to local cohomology at the maximal ideal for the deletion and the link of $i$, which Hochster's formula computes. It is the case $U=\{i\}$ of the coordinate-prime structure theorem (Theorem 6.2).
--
--   **Formalization note.** $H^q_{\mathfrak p_i}(\Bbbk[\Delta])$ is the platform's local cohomology `supportCohomology` with support in the variables $x_j$, $j\neq i$ (`vertexSupport i`), regarded as a $\Bbbk$-vector space. $H^q_{\mathfrak m'}$ of the deletion and of the link is the same construction for the restricted complexes on the vertex type $\{v:v\neq i\}$, with support in all variables (`deletionSupportField`, `linkSupportField`). The target is `vertexTensorTargetModule`, an $S'$-module whose underlying $\Bbbk$-vector space is the product of the deletion summand with the tensor product of the link summand and the ideal $x_i\Bbbk[x_i]$ (`positivePolynomialIdeal`); `positivePolynomialMonomial k n` is $x_i^{n+1}$. The $S'$-action on the source is through the renaming $S'\to S$. Graded pieces are the published `supportCohomologyPiece`s (ranges of the homogeneous Čech inclusions), and `rank : V ↪ ℕ` fixes the vertex order used for Čech signs. Items 2 and 3 are stated as membership equivalences: $x$ lies in the piece iff $\Phi(x)$ has the stated form. Item 4 is stated as the vanishing of the pieces with $c<0$ together with the existence of $\Bbbk$-linear isomorphisms of the pieces.
-- source:
--   https://arxiv.org/abs/2609.02858v1 (Localized Persistent Commutative Algebra), Section 2, §2.3 "The structure theorem", Theorem 2.5 (structure of vertex-prime local cohomology): the isomorphism of Z^n-graded S'-modules H^q_{p_i}(k[Δ]) ≅ H^q_{m'}(k[del_Δ(i)]) ⊕ (H^q_{m'}(k[link_Δ(i)]) ⊗_k x_i k[x_i]) and the multidegree formula (piece (c;b) ≅ deletion piece b for c = 0, link piece b for c ≥ 1, 0 for c ≤ -1). Setup (S', m', p_i, deletion and link over S') from Section 2.

import Definitions.hex_ea.hex_9b.Def_LPCA_VertexPrimeStructure_Equiv_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open LPCA

open CategoryTheory TensorProduct

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem LPCA.vertexPrimeStructureTheorem (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ) :
    ∃ Φ : supportCohomologyField k K (vertexSupport i) q ≃ₗ[k]
        vertexTensorTargetModule k K i q,
      (∀ (s : MvPolynomial {v : V // v ≠ i} k)
          (x : supportCohomologyField k K (vertexSupport i) q),
        Φ (MvPolynomial.rename (complementEmbedding i) s • x) = s • Φ x) ∧
      (∀ (b : {v : V // v ≠ i} → ℤ) (x : supportCohomologyField k K (vertexSupport i) q),
        x ∈ supportCohomologyPiece k rank K (vertexSupport i) (extendVertexDegree i 0 b) q ↔
          ∃ d ∈ supportCohomologyPiece k ((complementEmbedding i).trans rank)
              (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q,
            Φ x = ((d, 0) : deletionSupportField k K i q ×
              (linkSupportField k K i q ⊗[k] positivePolynomialIdeal k))) ∧
      (∀ (n : ℕ) (b : {v : V // v ≠ i} → ℤ)
          (x : supportCohomologyField k K (vertexSupport i) q),
        x ∈ supportCohomologyPiece k rank K (vertexSupport i)
            (extendVertexDegree i ((n : ℤ) + 1) b) q ↔
          ∃ l ∈ supportCohomologyPiece k ((complementEmbedding i).trans rank)
              (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q,
            Φ x = ((0, l ⊗ₜ[k] positivePolynomialMonomial k n) : deletionSupportField k K i q ×
              (linkSupportField k K i q ⊗[k] positivePolynomialIdeal k))) ∧
      (∀ a : V → ℤ, a i < 0 →
        supportCohomologyPiece k rank K (vertexSupport i) a q = ⊥) ∧
      (∀ b : {v : V // v ≠ i} → ℤ,
        Nonempty (supportCohomologyPiece k rank K (vertexSupport i) (extendVertexDegree i 0 b) q ≃ₗ[k]
          supportCohomologyPiece k ((complementEmbedding i).trans rank)
            (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q)) ∧
      (∀ (c : ℤ) (b : {v : V // v ≠ i} → ℤ), 1 ≤ c →
        Nonempty (supportCohomologyPiece k rank K (vertexSupport i) (extendVertexDegree i c b) q ≃ₗ[k]
          supportCohomologyPiece k ((complementEmbedding i).trans rank)
            (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q)) := by sorry
