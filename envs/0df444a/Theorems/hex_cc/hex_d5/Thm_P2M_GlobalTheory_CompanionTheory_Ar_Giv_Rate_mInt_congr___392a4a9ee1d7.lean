-- Prove2me | Theorems.hex_cc.hex_d5.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Giv_Rate_mInt_congr___392a4a9ee1d7
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Giv_Rate_mInt_congr___392a4a9ee1d7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:31:04.365714+00:00
-- url     : https://prove2.me/theorems/ccd599a2-f0e6-5f38-a453-7789e03458c3
-- title:
--   P2 M Global Theory Companion Theory Ar Giv Rate m Int congr   392a4a9ee1d7: P2 M Global Theory Companion Theory Ar Giv Rate m Int congr   392a4a9ee1d7
-- statement:
--   The P2 M Global Theory Companion Theory Ar Giv Rate m Int congr   392a4a9ee1d7 construction uses the P2 M Global Theory Companion Theory Ar Giv Rate m Int congr   392a4a9ee1d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConvergenceRateStatementHolds.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConvergenceRateStatementHolds.lean#L13-L20

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_85.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MaMeasureEqOfConst
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_30.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceRateStatementHolds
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Rate

theorem P2M_GlobalTheory_CompanionTheory_Ar_Giv_Rate_mInt_congr___392a4a9ee1d7 {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (Φ Ψ : Fin e → LocPot X) (h : ∀ i, (Φ i).φ = (Ψ i).φ) (g : X → ℝ) :
    mInt A Φ g = mInt A Ψ g := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Giv».«Rate».«mInt_congr_φ» := P2M_GlobalTheory_CompanionTheory_Ar_Giv_Rate_mInt_congr___392a4a9ee1d7
