-- Prove2me | Theorems.hex_7b.hex_92.Thm_GlobalTheory_CompanionTheory_LengthGL_hasFDerivAt_hs
-- name    : GlobalTheory.CompanionTheory.LengthGL.hasFDerivAt_hs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:02:24.601674+00:00
-- url     : https://prove2.me/theorems/7b9209c1-4178-5110-b66c-ad923606afaa
-- title:
--   Length GL: has FDeriv At hs
-- statement:
--   The Length GL construction uses the has FDeriv At hs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthFunctionFactsHold.lean#L135-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthFunctionFactsHold.lean#L135-L138

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LengthGL
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LengthGL.hasFDerivAt_hs (x : Mat n) : HasFDerivAt hs
    (∑ a, ∑ b, (2 : ℕ) • (innerSL ℝ (x a b)).comp (ent a b)) x := by sorry
