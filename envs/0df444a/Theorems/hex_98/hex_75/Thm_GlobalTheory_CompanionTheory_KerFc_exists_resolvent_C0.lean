-- Prove2me | Theorems.hex_98.hex_75.Thm_GlobalTheory_CompanionTheory_KerFc_exists_resolvent_C0
-- name    : GlobalTheory.CompanionTheory.KerFc.exists_resolvent_C0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:03:33.122848+00:00
-- url     : https://prove2.me/theorems/98752e2f-aca7-5cb9-ace2-346955d7a1d0
-- title:
--   Ker Fc: exists resolvent C0
-- statement:
--   The Ker Fc construction uses the exists resolvent C0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiResolventIdentity.lean#L25-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiResolventIdentity.lean#L25-L42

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

theorem GlobalTheory.CompanionTheory.KerFc.exists_resolvent_C0 : ∃ r : C₀(ℝ, ℂ), ∀ y, r y = (((1 + y ^ 2)⁻¹ : ℝ) : ℂ) := by sorry
