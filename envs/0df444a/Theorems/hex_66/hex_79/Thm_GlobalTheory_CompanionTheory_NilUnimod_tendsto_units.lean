-- Prove2me | Theorems.hex_66.hex_79.Thm_GlobalTheory_CompanionTheory_NilUnimod_tendsto_units
-- name    : GlobalTheory.CompanionTheory.NilUnimod.tendsto_units
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:15:35.427022+00:00
-- url     : https://prove2.me/theorems/66798027-e382-5635-9f23-0b4555c246ce
-- title:
--   Nil Unimod: tendsto units
-- statement:
--   The Nil Unimod construction uses the tendsto units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L308-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L308-L312

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_b9.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemNilSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilUnimod
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC (nilSet)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.NilUnimod.tendsto_units {f : ℕ → G n} (a : Tendsto (fun k => (f k).val) atTop (𝓝 1))
    (b : Tendsto (fun k => ((f k)⁻¹).val) atTop (𝓝 1)) : Tendsto f atTop (𝓝 1) := by sorry
