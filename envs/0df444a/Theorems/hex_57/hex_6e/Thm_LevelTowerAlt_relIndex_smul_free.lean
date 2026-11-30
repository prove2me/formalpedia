-- Prove2me | Theorems.hex_57.hex_6e.Thm_LevelTowerAlt_relIndex_smul_free
-- name    : LevelTowerAlt.relIndex_smul_free
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:54.532144+00:00
-- url     : https://prove2.me/theorems/576ec168-4ba6-4213-af32-e57b3b387044
-- title:
--   Level Tower Alt: rel Index smul free
-- statement:
--   The Level Tower Alt construction uses the rel Index smul free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemEig.lean#L33-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemEig.lean#L33-L57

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

theorem LevelTowerAlt.relIndex_smul_free {n : ℕ} (𝔞 : Ideal (𝓞 K)) (h𝔞 : 𝔞 ≠ ⊥) (E : Submodule (𝓞 K) (Fin n → 𝓞 K))
    (d : 𝓞 K) (hd : d ≠ 0) (hE : ∀ x, d • x ∈ E) :
    (𝔞 • E).toAddSubgroup.relIndex E.toAddSubgroup ≠ 0 ∧
      (𝔞 • E).toAddSubgroup.relIndex E.toAddSubgroup ≤ Ideal.absNorm 𝔞 ^ n := by sorry
