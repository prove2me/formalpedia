-- Prove2me | Theorems.hex_cc.hex_37.Thm_GlobalTheory_CompanionTheory_GeoVanish_exists_chart
-- name    : GlobalTheory.CompanionTheory.GeoVanish.exists_chart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:48:11.240233+00:00
-- url     : https://prove2.me/theorems/cc371fd5-f4ca-5dc7-aa11-e7463c4d26dd
-- title:
--   Geo Vanish: exists chart
-- statement:
--   The Geo Vanish construction uses the exists chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvalZeroOfMemHomogeneousIdeal.lean#L125-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvalZeroOfMemHomogeneousIdeal.lean#L125-L137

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

theorem GlobalTheory.CompanionTheory.GeoVanish.exists_chart (p : PSpace K N) : ∃ j, p ∈ Proj.basicOpen (grK K N) (X j : MvPolynomial (Fin (N + 1)) K) := by sorry
