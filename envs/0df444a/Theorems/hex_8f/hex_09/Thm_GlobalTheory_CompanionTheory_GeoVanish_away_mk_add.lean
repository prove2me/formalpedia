-- Prove2me | Theorems.hex_8f.hex_09.Thm_GlobalTheory_CompanionTheory_GeoVanish_away_mk_add
-- name    : GlobalTheory.CompanionTheory.GeoVanish.away_mk_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:48:11.574516+00:00
-- url     : https://prove2.me/theorems/8f09ab16-84de-519f-ab92-c839de435bdc
-- title:
--   Geo Vanish: away mk add
-- statement:
--   The Geo Vanish construction uses the away mk add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvalZeroOfMemHomogeneousIdeal.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvalZeroOfMemHomogeneousIdeal.lean#L20-L25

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

theorem GlobalTheory.CompanionTheory.GeoVanish.away_mk_add {x : MvPolynomial (Fin (N + 1)) K} (hx : x ∈ grK K N 1) (n : ℕ)
    {a b : MvPolynomial (Fin (N + 1)) K} (ha : a ∈ grK K N (n • 1)) (hb : b ∈ grK K N (n • 1))
    (hab : a + b ∈ grK K N (n • 1)) :
    Away.mk (grK K N) hx n (a + b) hab = Away.mk (grK K N) hx n a ha + Away.mk (grK K N) hx n b hb := by sorry
