-- Prove2me | Theorems.hex_ba.hex_c5.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_RegPhi_regAt___valAt_15d6ddbb455a
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_RegPhi_regAt___valAt_15d6ddbb455a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:31:15.346758+00:00
-- url     : https://prove2.me/theorems/bac5430b-8e88-5d02-b568-1ff2c6dfa73f
-- title:
--   P2 M Global Theory Companion Theory Ar PB Cov Graph Reg Phi reg At   val At 15d6ddbb455a: P2 M Global Theory Companion Theory Ar PB Cov Graph Reg Phi reg At   val At 15d6ddbb455a
-- statement:
--   The P2 M Global Theory Companion Theory Ar PB Cov Graph Reg Phi reg At   val At 15d6ddbb455a construction uses the P2 M Global Theory Companion Theory Ar PB Cov Graph Reg Phi reg At   val At 15d6ddbb455a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverBasePointRegular.lean#L152-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverBasePointRegular.lean#L152-L196

import Mathlib
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_8f.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBasePointRegular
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovGraph GlobalTheory.CompanionTheory.Ar.PB.CovGraph.RegPhi

theorem P2M_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_RegPhi_regAt___valAt_15d6ddbb455a : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (Φ' : Type) [Field Φ'] (y' : (Σ k, ι' k) → Φ') (M' : FlagModel y' Ψ N j) (Cv : FlagCover M' M) (zb : (Σ k, baseIdx ι' M'.blk k) → ℂ) (s : M.Ω), zb ∈ mcPts (mCoordIdeal M'.x) → RegAt M.x (mCoordIdeal (zb ∘ Cv.v)) s → RegAt M'.x (mCoordIdeal zb) (Cv.φ s) ∧ valAt M'.x (Cv.φ s) zb = valAt M.x s (zb ∘ Cv.v) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«PB».«CovGraph».«RegPhi».«regAt_φ_valAt» := P2M_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_RegPhi_regAt___valAt_15d6ddbb455a
