-- Prove2me | Theorems.hex_79.hex_e9.Thm_GlobalTheory_CompanionTheory_GeoTorus_mk_C_mul
-- name    : GlobalTheory.CompanionTheory.GeoTorus.mk_C_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:10:05.929548+00:00
-- url     : https://prove2.me/theorems/79e96698-5b90-5cf4-bbff-d185ae010d56
-- title:
--   Geo Torus: mk C mul
-- statement:
--   The Geo Torus construction uses the mk C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusMonomialEvalCompat.lean#L79-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusMonomialEvalCompat.lean#L79-L88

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

theorem GlobalTheory.CompanionTheory.GeoTorus.mk_C_mul {f u : MvPolynomial (Fin (N + 1)) K} {a n : ℕ} (hf : f ∈ grK K N a) (r : K)
    (hr : MvPolynomial.C r ∈ grK K N (0 • a)) (hu : u ∈ grK K N (n • a)) (h : MvPolynomial.C r * u ∈ grK K N (n • a)) :
    HomogeneousLocalization.Away.mk (grK K N) hf n (MvPolynomial.C r * u) h =
      HomogeneousLocalization.Away.mk (grK K N) hf 0 (MvPolynomial.C r) hr *
        HomogeneousLocalization.Away.mk (grK K N) hf n u hu := by sorry
