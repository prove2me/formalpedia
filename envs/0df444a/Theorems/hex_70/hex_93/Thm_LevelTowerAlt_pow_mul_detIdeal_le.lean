-- Prove2me | Theorems.hex_70.hex_93.Thm_LevelTowerAlt_pow_mul_detIdeal_le
-- name    : LevelTowerAlt.pow_mul_detIdeal_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:38.188926+00:00
-- url     : https://prove2.me/theorems/70931fe8-399b-5f4f-ba68-ff647ef7ff81
-- title:
--   Level Tower Alt: pow mul det Ideal le
-- statement:
--   The Level Tower Alt construction uses the pow mul det Ideal le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemEig.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemEig.lean#L19-L31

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
variable {K : Type} [Field K] [NumberField K]
omit [NumberField K]

theorem LevelTowerAlt.pow_mul_detIdeal_le {n : ℕ} (𝔞 : Ideal (𝓞 K)) (E : Submodule (𝓞 K) (Fin n → 𝓞 K)) :
    𝔞 ^ n * detIdeal E ≤ detIdeal (𝔞 • E) := by sorry
