-- Prove2me | Theorems.hex_aa.hex_d8.Thm_GlobalTheory_SphTheta_IntTranslate_exists_min_of_preorder
-- name    : GlobalTheory.SphTheta.IntTranslate.exists_min_of_preorder
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:02:30.746924+00:00
-- url     : https://prove2.me/theorems/aad824fa-02c2-52c3-80b2-562bf3df9d06
-- title:
--   Int Translate: exists min of preorder
-- statement:
--   The Int Translate construction uses the exists min of preorder property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumDiagOrderEqOfIntegralTranslateIndicatorRelati.lean#L137-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumDiagOrderEqOfIntegralTranslateIndicatorRelati.lean#L137-L165

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_29.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSymmetricElementaryDivisorsUnitary
import Definitions.hex_f2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumDiagOrderEqOfIntegralTranslateIndicatorRelati
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.IntTranslate
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {m : ℕ}

theorem GlobalTheory.SphTheta.IntTranslate.exists_min_of_preorder {κ : Type} (R : κ → κ → Prop) (hR : ∀ x, R x x)
    (ht : ∀ x y z, R x y → R y z → R x z) :
    ∀ s : Finset κ, s.Nonempty → ∃ k ∈ s, ∀ l ∈ s, R l k → R k l := by sorry
