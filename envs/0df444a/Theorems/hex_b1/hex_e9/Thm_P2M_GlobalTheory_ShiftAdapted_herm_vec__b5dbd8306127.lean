-- Prove2me | Theorems.hex_b1.hex_e9.Thm_P2M_GlobalTheory_ShiftAdapted_herm_vec__b5dbd8306127
-- name    : P2M_GlobalTheory_ShiftAdapted_herm_vec__b5dbd8306127
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:30:50.64149+00:00
-- url     : https://prove2.me/theorems/b1e91727-6dc1-5bb9-9f1c-f396f0a08e24
-- title:
--   P2 M Global Theory Shift Adapted herm vec  b5dbd8306127: P2 M Global Theory Shift Adapted herm vec  b5dbd8306127
-- statement:
--   The P2 M Global Theory Shift Adapted herm vec  b5dbd8306127 construction uses the P2 M Global Theory Shift Adapted herm vec  b5dbd8306127 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeBTripleFifthForm.lean#L56-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeBTripleFifthForm.lean#L56-L72

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
import Definitions.hex_83.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleHypothesisFormStatement
import Definitions.hex_79.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBFlipShifted
import Definitions.hex_3e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorIsotropicTranslationCharSplit
import Definitions.hex_46.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleFifthForm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
noncomputable section
open GlobalTheory GlobalTheory.ShiftAdapted
open GlobalTheory.PlaneBasis GlobalTheory.ShiftCoords
open GlobalTheory.FlipMatch (coX coY pairM)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_ShiftAdapted_herm_vec__b5dbd8306127 {B : Base F E} {b : ℕ} {H : Plane E (b + 2) b} {Y : Spc F E (b + 2)} {Y₁ : Spc F E b}
    (hH : H.IsAdapted σ B Y Y₁ 0 (b + 1)) {v : Pl F} (t : E →ₐ[F] Fv F v) :
    ((basV t H)ᵀ * Y.J.map t) *ᵥ (fun s => t (σ (H.y s))) = Pi.single 0 1 := by sorry

alias «GlobalTheory».«ShiftAdapted».«herm_vec'» := P2M_GlobalTheory_ShiftAdapted_herm_vec__b5dbd8306127
