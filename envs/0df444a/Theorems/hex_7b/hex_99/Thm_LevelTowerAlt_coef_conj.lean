-- Prove2me | Theorems.hex_7b.hex_99.Thm_LevelTowerAlt_coef_conj
-- name    : LevelTowerAlt.coef_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:54:41.352333+00:00
-- url     : https://prove2.me/theorems/7b99af06-0c3b-5b4b-bae3-2e61413c7d16
-- title:
--   Level Tower Alt: coef conj
-- statement:
--   The Level Tower Alt construction uses the coef conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L141-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L141-L143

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

theorem LevelTowerAlt.coef_conj (j : Module.Free.ChooseBasisIndex ℤ (𝓞 E)) (s : 𝓞 E →+* ℂ) :
    coef j ((starRingEnd ℂ).comp s) = conj (coef j s) := by sorry
