-- Prove2me | Theorems.hex_bd.hex_39.Thm_LevelTowerAlt_exists_smul_mem_eig
-- name    : LevelTowerAlt.exists_smul_mem_eig
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:55:31.767489+00:00
-- url     : https://prove2.me/theorems/bd39bf5f-dd0d-5e3f-8e90-621e43e420ee
-- title:
--   Level Tower Alt: exists smul mem eig
-- statement:
--   The Level Tower Alt construction uses the exists smul mem eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemEig.lean#L206-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemEig.lean#L206-L210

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
variable {E Ψ : Type} [Field E] [NumberField E] (A : LinPt E L Ψ V)

theorem LevelTowerAlt.exists_smul_mem_eig (s : Ψ ⊕ Ψ) {x : V} (hx : x ∈ eigSp A.ρ (A.σ s)) :
    ∃ c : 𝓞 L, c ≠ 0 ∧ c • x ∈ A.eig s := by sorry
