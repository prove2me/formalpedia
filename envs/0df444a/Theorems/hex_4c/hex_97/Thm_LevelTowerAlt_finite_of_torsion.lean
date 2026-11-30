-- Prove2me | Theorems.hex_4c.hex_97.Thm_LevelTowerAlt_finite_of_torsion
-- name    : LevelTowerAlt.finite_of_torsion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:12:37.760043+00:00
-- url     : https://prove2.me/theorems/4c97fc3b-52b9-53e1-a795-0345e566ff2f
-- title:
--   Level Tower Alt: finite of torsion
-- statement:
--   The Level Tower Alt construction uses the finite of torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteOfTorsion.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteOfTorsion.lean#L55-L66

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] {M N : Type} [AddCommGroup M] [Module (𝓞 E) M] [AddCommGroup N]
  [Module (𝓞 E) N]

theorem LevelTowerAlt.finite_of_torsion [Module.Finite (𝓞 E) M] (h : Module.IsTorsion (𝓞 E) M) : Finite M := by sorry
