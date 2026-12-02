-- Prove2me | Theorems.hex_7a.hex_c5.Thm_GlobalTheory_CompanionTheory_GeoTorus_yS_pow
-- name    : GlobalTheory.CompanionTheory.GeoTorus.yS_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:10:05.764172+00:00
-- url     : https://prove2.me/theorems/7ac5f81a-ba46-56f5-b6d0-3a48ef84536f
-- title:
--   Geo Torus: y S pow
-- statement:
--   The Geo Torus construction uses the y S pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusMonomialEvalCompat.lean#L122-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusMonomialEvalCompat.lean#L122-L124

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_7b.hex_25.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassGenus
import Definitions.hex_90.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusMonomialEvalCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoTorus
variable {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ}

theorem GlobalTheory.CompanionTheory.GeoTorus.yS_pow {m : ℕ} (y : Fin m → MvPolynomial (Fin (N + 1)) K) (S : Finset (Fin m)) (j : ℕ) :
    yS y S ^ j = ∏ k, y k ^ bS S j k := by sorry
