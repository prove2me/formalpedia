-- Prove2me | Theorems.hex_cc.hex_16.Thm_GlobalTheory_T_alpha_beta_adjoint_exact
-- name    : GlobalTheory.T.alpha_beta_adjoint_exact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:03:28.25613+00:00
-- url     : https://prove2.me/theorems/cc16de16-f0e3-5712-8035-4f5b312bf843
-- title:
--   T: alpha beta adjoint exact
-- statement:
--   The T construction uses the alpha beta adjoint exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AlphaBetaAdjointExactStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AlphaBetaAdjointExactStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ff.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaAdjointExact
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_84.hex_88.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaAdjointExactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.alpha_beta_adjoint_exact : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O), (∀ u y, u ⬝ᵥ beta B p y = pairH B (alpha B p u) y) ∧ beta B p ∘ₗ alpha B p = 0 := by sorry
