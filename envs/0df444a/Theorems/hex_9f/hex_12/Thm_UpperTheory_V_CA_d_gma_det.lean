-- Prove2me | Theorems.hex_9f.hex_12.Thm_UpperTheory_V_CA_d_gma_det
-- name    : UpperTheory.V.CA.d_gma_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:40:26.375652+00:00
-- url     : https://prove2.me/theorems/9f123e3b-0f71-543f-a35e-b64206d2cc88
-- title:
--   CA: d gma det
-- statement:
--   The CA construction uses the d gma det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/DGmaDet.lean#L80-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/DGmaDet.lean#L80-L136

import Definitions.hex_e1.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_OfDetToDet
import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_d0.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DExtPoly
import Definitions.hex_66.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DCorner
import Definitions.hex_ee.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DTrCoeff
import Definitions.hex_9e.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_BcChiTmul
import Definitions.hex_be.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmaDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA

theorem UpperTheory.V.CA.d_gma_det :
    ∀ {n : ℕ} {A E : Type} [CommRing A] [Ring E] [Algebra A E] (D : Det n A E) (e : Fin n → E), D.IsCH → CompleteOrthogonalIdempotents e → (∀ i, D.D A[X] (1 + X ⊗ₜ e i) = 1 + X) → ∀ (S : Type) [CommRing S] [Algebra A S] (r : E →ₐ[A] Matrix (Fin n) (Fin n) S), (∀ i, r (e i) = Matrix.single i i 1) → ∀ (T : Type) [CommRing T] [Algebra A T] [Algebra S T] [IsScalarTower A S T] {ι : Type} [Fintype ι] (t : ι → T) (x : ι → E), D.D T (∑ a, t a ⊗ₜ x a) = (∑ a, t a • (r (x a)).map (algebraMap S T)).det := by sorry
