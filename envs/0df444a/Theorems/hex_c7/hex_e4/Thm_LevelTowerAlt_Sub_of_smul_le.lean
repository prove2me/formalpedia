-- Prove2me | Theorems.hex_c7.hex_e4.Thm_LevelTowerAlt_Sub_of_smul_le
-- name    : LevelTowerAlt.Sub.of_smul_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:54:49.210399+00:00
-- url     : https://prove2.me/theorems/c7e4364b-4423-5ac8-9f77-4798a7394730
-- title:
--   Sub: of smul le
-- statement:
--   The Sub construction uses the of smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemEig.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemEig.lean#L77-L79

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
import Definitions.hex_a4.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherFurther
import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
open scoped Pointwise
set_option linter.unusedSectionVars false
variable {L V : Type} [Field L] [NumberField L] [AddCommGroup V] [Module L V] [Module (𝓞 L) V]
  [IsScalarTower (𝓞 L) L V]
omit [Module L V] [IsScalarTower (𝓞 L) L V] [NumberField L]

theorem LevelTowerAlt.Sub.of_smul_le {X Y : Submodule (𝓞 L) V} {𝔞 : Ideal (𝓞 L)} (h𝔞 : 𝔞 ≠ ⊥) (h : 𝔞 • X ≤ Y) : Sub X Y := by sorry
