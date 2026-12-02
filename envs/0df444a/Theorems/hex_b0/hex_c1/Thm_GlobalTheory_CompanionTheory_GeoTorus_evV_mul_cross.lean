-- Prove2me | Theorems.hex_b0.hex_c1.Thm_GlobalTheory_CompanionTheory_GeoTorus_evV_mul_cross
-- name    : GlobalTheory.CompanionTheory.GeoTorus.evV_mul_cross
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:10:05.905878+00:00
-- url     : https://prove2.me/theorems/b0c1470a-0af6-5b92-9e6e-9943fa301f5f
-- title:
--   Geo Torus: ev V mul cross
-- statement:
--   The Geo Torus construction uses the ev V mul cross property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusMonomialEvalCompat.lean#L28-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusMonomialEvalCompat.lean#L28-L48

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

theorem GlobalTheory.CompanionTheory.GeoTorus.evV_mul_cross (i : X ⟶ PSpace K N) {f g u : MvPolynomial (Fin (N + 1)) K} {a b n m : ℕ}
    (hf : f ∈ grK K N a) (hg : g ∈ grK K N b) (V : X.Opens)
    (hVf : V ≤ i ⁻¹ᵁ Proj.basicOpen (grK K N) f) (hVg : V ≤ i ⁻¹ᵁ Proj.basicOpen (grK K N) g)
    (hu : u ∈ grK K N (n • a)) (hu' : u ∈ grK K N (m • b)) (hfn : f ^ n ∈ grK K N (m • b)) :
    evV i f V hVf (HomogeneousLocalization.Away.mk (grK K N) hf n u hu) *
        evV i g V hVg (HomogeneousLocalization.Away.mk (grK K N) hg m (f ^ n) hfn) =
      evV i g V hVg (HomogeneousLocalization.Away.mk (grK K N) hg m u hu') := by sorry
