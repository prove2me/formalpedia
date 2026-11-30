-- Prove2me | Theorems.hex_55.hex_5e.Thm_LevelTowerAlt_proj_act
-- name    : LevelTowerAlt.proj_act
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:32.112153+00:00
-- url     : https://prove2.me/theorems/555e4a35-60fd-4bdd-a2b8-460d728197d4
-- title:
--   Level Tower Alt: proj act
-- statement:
--   The Level Tower Alt construction uses the proj act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L197-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L197-L203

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
variable {E : Type} [Field E] [NumberField E]
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable (ρ : 𝓞 E →+* Module.End ℂ W)

theorem LevelTowerAlt.proj_act (s : 𝓞 E →+* ℂ) (a : 𝓞 E) (x : W) : proj ρ s (ρ a x) = s a • proj ρ s x := by sorry
