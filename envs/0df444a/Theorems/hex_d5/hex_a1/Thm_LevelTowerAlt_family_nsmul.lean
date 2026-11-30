-- Prove2me | Theorems.hex_d5.hex_a1.Thm_LevelTowerAlt_family_nsmul
-- name    : LevelTowerAlt.family_nsmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:01:30.198127+00:00
-- url     : https://prove2.me/theorems/d5a1db9e-a1e4-5b4f-be1e-15d2ef7b1b8a
-- title:
--   Level Tower Alt: family nsmul
-- statement:
--   The Level Tower Alt construction uses the family nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteOfTorsion.lean#L132-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteOfTorsion.lean#L132-L136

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
omit [NumberField E]

theorem LevelTowerAlt.family_nsmul {I : Submodule (𝓞 E) M} {r : ℕ} {v : Fin r → M} {x : M} (hx : x ∈ I) :
    (((Submodule.span (𝓞 E) (Set.range v)).toAddSubgroup.relIndex I.toAddSubgroup : ℕ) : 𝓞 E) • x ∈
      Submodule.span (𝓞 E) (Set.range v) := by sorry
