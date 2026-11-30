-- Prove2me | Theorems.hex_93.hex_0d.Thm_GlobalTheory_SUWt_wt_iff
-- name    : GlobalTheory.SUWt.wt_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:20:27.484914+00:00
-- url     : https://prove2.me/theorems/930d9991-b161-5452-9936-83c51ee86c05
-- title:
--   SUWt: wt iff
-- statement:
--   The SUWt construction uses the wt iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L153-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L153-L183

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_21.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightsOfExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUWt
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {m : ℤ} {π' π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.SUWt.wt_iff (hn : 1 ≤ n) (he : Ext ε m π' π) (μ : Fin n → ℝ) (v : H) (hv : v ≠ 0) :
    IsWtOn (Kset ε) π μ v ↔ ∑ a, μ a = (m : ℝ) ∧ IsWtS π' (fun a => μ a - (m : ℝ) / n) v := by sorry
