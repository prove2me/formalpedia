-- Prove2me | Theorems.hex_5f.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_aeval_eq_zero_of_mem_mCoordIdeal
-- name    : GlobalTheory.CompanionTheory.Ar.PB.CovGraph.aeval_eq_zero_of_mem_mCoordIdeal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:53:32.720167+00:00
-- url     : https://prove2.me/theorems/5fa82730-8097-5671-9c27-7241da3060ee
-- title:
--   Cov Graph: aeval eq zero of mem m Coord Ideal
-- statement:
--   The Cov Graph construction uses the aeval eq zero of mem m Coord Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MultiprojectivePointsNonempty.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MultiprojectivePointsNonempty.lean#L19-L32

import Mathlib
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_83.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultiprojectivePointsNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovGraph

theorem GlobalTheory.CompanionTheory.Ar.PB.CovGraph.aeval_eq_zero_of_mem_mCoordIdeal {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {Ω : Type} [Field Ω] {x : (Σ k, ι k) → Ω} {f : MRing ι} (hf : f ∈ mCoordIdeal x) : aeval x f = 0 := by sorry
