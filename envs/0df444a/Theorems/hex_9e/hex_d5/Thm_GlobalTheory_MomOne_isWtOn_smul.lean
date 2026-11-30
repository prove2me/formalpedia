-- Prove2me | Theorems.hex_9e.hex_d5.Thm_GlobalTheory_MomOne_isWtOn_smul
-- name    : GlobalTheory.MomOne.isWtOn_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:01:00.110688+00:00
-- url     : https://prove2.me/theorems/9ed55968-46e3-5a5a-9549-cc9ea4f0e7f0
-- title:
--   Mom One: is Wt On smul
-- statement:
--   The Mom One construction uses the is Wt On smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralLeOfHighest.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralLeOfHighest.lean#L69-L72

import Mathlib
import Definitions.hex_d6.hex_7b.Def_Formalism_PeriodIntegrals_IsLowUnitH
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyExistsAndAny
import Definitions.hex_19.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralLeOfHighest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MomOne
open PI.UpqRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.MomOne.isWtOn_smul {Λ : Fin n → ℝ} {v : H} (hv : IsWtOn (Kset ε) τ Λ v) (a : ℂ) :
    IsWtOn (Kset ε) τ Λ (a • v) := by sorry
