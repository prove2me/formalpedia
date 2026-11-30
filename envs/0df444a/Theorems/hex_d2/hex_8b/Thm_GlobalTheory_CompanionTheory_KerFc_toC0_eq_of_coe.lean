-- Prove2me | Theorems.hex_d2.hex_8b.Thm_GlobalTheory_CompanionTheory_KerFc_toC0_eq_of_coe
-- name    : GlobalTheory.CompanionTheory.KerFc.toC0_eq_of_coe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:04:05.218878+00:00
-- url     : https://prove2.me/theorems/d28b57bc-e34d-5aa0-8146-53741f36dfbb
-- title:
--   Ker Fc: to C0 eq of coe
-- statement:
--   The Ker Fc construction uses the to C0 eq of coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiResolventIdentity.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiResolventIdentity.lean#L16-L23

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_b2.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiResolventIdentity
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

theorem GlobalTheory.CompanionTheory.KerFc.toC0_eq_of_coe (p : C₀(ℝ, ℂ)) (f : ℝ → ℂ) (h : ∀ y, p y = f y) : toC0 f = p := by sorry
