-- Prove2me | Theorems.hex_87.hex_42.Thm_GlobalTheory_CompanionTheory_KerFc_LeftTranslateSobolev_mul_mem
-- name    : GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev.mul_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:27:15.337729+00:00
-- url     : https://prove2.me/theorems/874234b5-5d41-44c2-949d-f2d7cef689fd
-- title:
--   Left Translate Sobolev: mul mem
-- statement:
--   The Left Translate Sobolev construction uses the mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftTranslateSobolev.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftTranslateSobolev.lean#L23-L25

import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_8d.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftTranslateSobolev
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev.mul_mem {x y : Mat n} (hx : x ∈ GLs n) (hy : y ∈ GLs n) : x * y ∈ GLs n := by sorry
