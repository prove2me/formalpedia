-- Prove2me | Theorems.hex_94.hex_78.Thm_GlobalTheory_SUWt_sum_eq_of_wt
-- name    : GlobalTheory.SUWt.sum_eq_of_wt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:44:00.415063+00:00
-- url     : https://prove2.me/theorems/947808b4-a9cf-5f06-8dfe-f388550503e3
-- title:
--   SUWt: sum eq of wt
-- statement:
--   The SUWt construction uses the sum eq of wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L118-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L118-L139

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

theorem GlobalTheory.SUWt.sum_eq_of_wt (he : Ext ε m π' π) {μ : Fin n → ℝ} {v : H} (hv : v ≠ 0) (hw : IsWtOn (Kset ε) π μ v) :
    ∑ a, μ a = (m : ℝ) := by sorry
