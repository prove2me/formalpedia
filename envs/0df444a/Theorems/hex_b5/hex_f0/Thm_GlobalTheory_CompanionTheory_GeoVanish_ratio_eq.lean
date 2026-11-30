-- Prove2me | Theorems.hex_b5.hex_f0.Thm_GlobalTheory_CompanionTheory_GeoVanish_ratio_eq
-- name    : GlobalTheory.CompanionTheory.GeoVanish.ratio_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:49:10.265127+00:00
-- url     : https://prove2.me/theorems/b5f0504a-6dd7-4195-b902-3a9e0068e815
-- title:
--   Geo Vanish: ratio eq
-- statement:
--   The Geo Vanish construction uses the ratio eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvalZeroOfMemHomogeneousIdeal.lean#L139-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvalZeroOfMemHomogeneousIdeal.lean#L139-L149

import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_50.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalZeroOfMemHomogeneousIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoVanish
open HomogeneousLocalization MvPolynomial
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.CompanionTheory.GeoVanish.ratio_eq {g x f : MvPolynomial (Fin (N + 1)) K} {e s : ℕ} (hg : g ∈ grK K N e) (hx : x ∈ grK K N 1)
    (hf : f ∈ grK K N (s • e)) (hf1 : f ∈ grK K N ((s • e) • 1)) (hxs : x ^ (s • e) ∈ grK K N (s • e)) :
    awayMap (grK K N) hx (rfl : g * x = g * x) (Away.mk (grK K N) hg s f hf) =
      awayMap (grK K N) hx (rfl : g * x = g * x) (Away.mk (grK K N) hg s (x ^ (s • e)) hxs) *
        awayMap (grK K N) hg (mul_comm g x) (Away.mk (grK K N) hx (s • e) f hf1) := by sorry
