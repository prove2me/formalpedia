-- Prove2me | Theorems.hex_d8.hex_34.Thm_GlobalTheory_HodgeCurvPoint_dotProduct_mulVec_eq_form
-- name    : GlobalTheory.HodgeCurvPoint.dotProduct_mulVec_eq_form
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T23:48:48.415059+00:00
-- url     : https://prove2.me/theorems/d8342db3-205e-4e64-8eaa-24657e033a44
-- title:
--   Hodge Curv Point: dot Product mul Vec eq form
-- statement:
--   The Hodge Curv Point construction uses the dot Product mul Vec eq form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeCurvatureDualMetricPointwiseBound.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeCurvatureDualMetricPointwiseBound.lean#L52-L54

import Mathlib
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_c5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCurvatureDualMetricPointwiseBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram GlobalTheory.HermFrame
noncomputable section
open GlobalTheory GlobalTheory.HodgeCurvPoint
variable {g : ℕ}

theorem GlobalTheory.HodgeCurvPoint.dotProduct_mulVec_eq_form {M : Matrix (Fin g) (Fin g) ℂ} (hM : M.IsSymm)
    (u v : Fin g → ℂ) : u ⬝ᵥ M *ᵥ v = form M v (star u) := by sorry
