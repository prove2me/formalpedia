-- Prove2me | Theorems.hex_8e.hex_ff.Thm_CovariantLearning_proposition_3
-- name    : CovariantLearning.proposition_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:37.304914+00:00
-- url     : https://prove2.me/theorems/8effc6c6-cf79-5406-9623-d366bdf39663
-- title:
--   Proposition 3 — U_G(H) − Wr_n duality: commutant of {V^{⊗n}} = span R(Wr_n)
-- statement:
--   **Proposition 3** (`U_G(H)`–`Wr_n` duality), arXiv:2609.39280v1, p. 11. The commutant of `{V^{⊗n} : V ∈ U_G(H)}` is the complex span of `{R(g, σ) : (g, σ) ∈ Wr_n}`.
--
--   Differences from the source:
--   - reading: a compact group G and a (finite-dimensional) unitary representation, decomposed by Peter–Weyl and integrated with Haar measure → a compact topological group and a continuous homomorphism U : G →* U(ℂ^ι); reason: Peter–Weyl and the Haar integrals the paper uses presuppose continuity; finite groups carry the discrete topology and are included
--   - encoding: Comm{V^{⊗n} | V ∈ U_G(H)} and span_ℂ R(Wr_n) → sets of matrices on the basis Fin n → ι; R(g,σ) = (⊗_i U(g_i)) π(σ) with the wreath elements as pairs (g, σ); reason: same objects
-- source:
--   arXiv:2609.39280v1, Proposition 3, p. 11

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_34.hex_c5.Def_CovariantLearning_Wreath

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Proposition 3** (`U_G(H)`–`Wr_n` duality), arXiv:2609.39280v1, p. 11. The commutant of
`{V^{⊗n} : V ∈ U_G(H)}` is the complex span of `{R(g, σ) : (g, σ) ∈ Wr_n}`. -/
theorem proposition_3 {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : G →* UMat ι) (hU : Continuous fun g => rm U g) (n : ℕ) :
    {X : Matrix (Fin n → ι) (Fin n → ι) ℂ |
        ∀ V ∈ UG (rm U), X * tpow n (V : Matrix ι ι ℂ) = tpow n (V : Matrix ι ι ℂ) * X} =
      (Submodule.span ℂ (Set.range (wrRep (rm U) n)) : Set (Matrix (Fin n → ι) (Fin n → ι) ℂ)) := by sorry

end CovariantLearning
