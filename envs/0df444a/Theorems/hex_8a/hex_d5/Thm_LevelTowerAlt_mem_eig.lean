-- Prove2me | Theorems.hex_8a.hex_d5.Thm_LevelTowerAlt_mem_eig
-- name    : LevelTowerAlt.mem_eig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:54:42.161333+00:00
-- url     : https://prove2.me/theorems/8ad51111-56d2-51ab-a793-bf9e455df021
-- title:
--   Level Tower Alt: mem eig
-- statement:
--   The Level Tower Alt construction uses the mem eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L165-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L165-L167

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

theorem LevelTowerAlt.mem_eig {k V O : Type} [CommRing k] [AddCommGroup V] [Module k V] [CommRing O]
    {ρ : O →+* Module.End k V} {s : O →+* k} {x : V} : x ∈ eigSp ρ s ↔ ∀ a, ρ a x = s a • x := by sorry
