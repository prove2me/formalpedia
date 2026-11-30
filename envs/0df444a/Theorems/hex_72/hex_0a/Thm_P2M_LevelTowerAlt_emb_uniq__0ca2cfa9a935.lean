-- Prove2me | Theorems.hex_72.hex_0a.Thm_P2M_LevelTowerAlt_emb_uniq__0ca2cfa9a935
-- name    : P2M_LevelTowerAlt_emb_uniq__0ca2cfa9a935
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:54:43.723894+00:00
-- url     : https://prove2.me/theorems/720a0234-e136-53e2-ac37-ed216fbc5cd4
-- title:
--   P2 M Level Tower Alt emb uniq  0ca2cfa9a935: P2 M Level Tower Alt emb uniq  0ca2cfa9a935
-- statement:
--   The P2 M Level Tower Alt emb uniq  0ca2cfa9a935 construction uses the P2 M Level Tower Alt emb uniq  0ca2cfa9a935 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/EmbEquivSymmApply.lean#L76-L80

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

theorem P2M_LevelTowerAlt_emb_uniq__0ca2cfa9a935 {w w' : (𝓞 E →+* ℂ) → W}
    (h : ∀ a, ∑ s : 𝓞 E →+* ℂ, s a • w s = ∑ s : 𝓞 E →+* ℂ, s a • w' s) (s : 𝓞 E →+* ℂ) : w s = w' s := by sorry

alias «LevelTowerAlt».«emb_uniq₂» := P2M_LevelTowerAlt_emb_uniq__0ca2cfa9a935
