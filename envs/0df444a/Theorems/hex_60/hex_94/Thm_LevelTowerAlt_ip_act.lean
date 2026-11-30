-- Prove2me | Theorems.hex_60.hex_94.Thm_LevelTowerAlt_ip_act
-- name    : LevelTowerAlt.ip_act
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:55:00.806966+00:00
-- url     : https://prove2.me/theorems/60947c00-f8db-5891-9cf0-2069ce5a0d5e
-- title:
--   Level Tower Alt: ip act
-- statement:
--   The Level Tower Alt construction uses the ip act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L400-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L400-L410

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)

theorem LevelTowerAlt.ip_act (a : 𝓞 E) (x y : Fin g → ℂ) :
    R.ip x (R.B a y) = ∑ s : 𝓞 E →+* ℂ, s a * R.ip (proj R.B s x) (proj R.B s y) := by sorry
