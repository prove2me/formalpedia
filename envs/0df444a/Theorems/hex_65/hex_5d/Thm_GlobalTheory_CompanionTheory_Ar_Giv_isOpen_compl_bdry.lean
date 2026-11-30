-- Prove2me | Theorems.hex_65.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isOpen_compl_bdry
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.isOpen_compl_bdry
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:44:57.172949+00:00
-- url     : https://prove2.me/theorems/655d702f-026b-50cc-9763-fb33019397fb
-- title:
--   Giv: is Open compl bdry
-- statement:
--   The Giv construction uses the is Open compl bdry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularFamilyC2PullbackOfSection.lean#L11-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularFamilyC2PullbackOfSection.lean#L11-L37

import Mathlib
import Definitions.hex_52.hex_50.Def_ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
import Definitions.hex_9d.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFamilyC2PullbackOfSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Giv.isOpen_compl_bdry {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
    {L : LocPot X} {s : X → X → ℂ} (hs : IsSection A L s) : IsOpen (bdry s)ᶜ := by sorry
