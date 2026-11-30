-- Prove2me | Theorems.hex_7f.hex_50.Thm_GlobalTheory_TorusScale_pow_bound
-- name    : GlobalTheory.TorusScale.pow_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:05:32.651204+00:00
-- url     : https://prove2.me/theorems/7f50580d-419e-59ad-87f5-7adb2e7ae44b
-- title:
--   Torus Scale: pow bound
-- statement:
--   The Torus Scale construction uses the pow bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnitaryTorusScaleBesselCharacter.lean#L198-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnitaryTorusScaleBesselCharacter.lean#L198-L205

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Definitions.hex_5a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryTorusScaleBesselCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TorusScale
variable {k r : ℕ}

theorem GlobalTheory.TorusScale.pow_bound {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : m ≤ r) :
    (x / 2) ^ m ≤ max (x / 2) (2 / x) ^ r ∧ (2 / x) ^ m ≤ max (x / 2) (2 / x) ^ r := by sorry
