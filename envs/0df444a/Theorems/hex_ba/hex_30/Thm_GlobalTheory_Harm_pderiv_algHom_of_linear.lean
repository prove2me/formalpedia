-- Prove2me | Theorems.hex_ba.hex_30.Thm_GlobalTheory_Harm_pderiv_algHom_of_linear
-- name    : GlobalTheory.Harm.pderiv_algHom_of_linear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:02:05.210707+00:00
-- url     : https://prove2.me/theorems/ba30d1dc-f366-43f7-bf3a-8cf1f7af3751
-- title:
--   Harm: pderiv alg Hom of linear
-- statement:
--   The Harm construction uses the pderiv alg Hom of linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/EventuallyExistsMulIsLowerTriangular.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/EventuallyExistsMulIsLowerTriangular.lean#L15-L36

import Mathlib
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SumFinsuppAntidiagProdPowDivMultiFactorial
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Topology Filter
open GlobalTheory.MvPoly
open GlobalTheory GlobalTheory.Harm
variable {σ τ : Type*} [Fintype σ] [Fintype τ]

theorem GlobalTheory.Harm.pderiv_algHom_of_linear {R : Type*} [CommRing R]
    (G : MvPolynomial τ R →ₐ[R] MvPolynomial σ R) (M : σ → τ → R)
    (hG : ∀ j, G (X j) = ∑ i, M i j • X i) (i : σ) (Q : MvPolynomial τ R) :
    pderiv i (G Q) = ∑ j, M i j • G (pderiv j Q) := by sorry
