-- Prove2me | Theorems.hex_b8.hex_aa.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_Bn_props
-- name    : GlobalTheory.CompanionTheory.WaveFc.Asm.Bn_props
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:22:39.159546+00:00
-- url     : https://prove2.me/theorems/b8aa83fa-a816-536a-ab65-d44d0d96b4b7
-- title:
--   Asm: Bn props
-- statement:
--   The Asm construction uses the Bn props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusFirstAssumption.lean#L195-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalCalculusFirstAssumption.lean#L195-L204

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveFc GlobalTheory.CompanionTheory.WaveFc.Asm
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.WaveFc.Asm.Bn_props [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
    (hL : LgFacts) (hR : RCalc) (hCp : CptSob) (E : KMod n) {f : Mat n → E.V} (hf : f ∈ CE E) (hc : Cpt f) (N : ℕ) :
    Bn f N ∈ CE E ∧ Cpt (Bn f N) := by sorry
