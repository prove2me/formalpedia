-- Prove2me | Theorems.hex_d2.hex_3c.Thm_P2M_GlobalTheory_CovDom_norm_sq_unrealify__d16458fbc93e
-- name    : P2M_GlobalTheory_CovDom_norm_sq_unrealify__d16458fbc93e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:56:11.212484+00:00
-- url     : https://prove2.me/theorems/d23cec91-d3f3-51fb-8e99-620d3c1def18
-- title:
--   P2 M Global Theory Cov Dom norm sq unrealify  d16458fbc93e: P2 M Global Theory Cov Dom norm sq unrealify  d16458fbc93e
-- statement:
--   The P2 M Global Theory Cov Dom norm sq unrealify  d16458fbc93e construction uses the P2 M Global Theory Cov Dom norm sq unrealify  d16458fbc93e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePiPointsAtInfinitePlacesCMTypeImage.lean#L82-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePiPointsAtInfinitePlacesCMTypeImage.lean#L82-L90

import Mathlib
import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_72.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadical
import Definitions.hex_f9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePiPointsAtInfinitePlacesCMTypeImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovDom
variable {k r : ℕ}

theorem P2M_GlobalTheory_CovDom_norm_sq_unrealify__d16458fbc93e {m : ℕ} (x : EuclideanSpace ℝ (Fin m × Fin m × Bool)) :
    ‖x‖ ^ 2 = ∑ i, ∑ j, ‖unrealify x i j‖ ^ 2 := by sorry

alias «GlobalTheory».«CovDom».«norm_sq_unrealify'» := P2M_GlobalTheory_CovDom_norm_sq_unrealify__d16458fbc93e
