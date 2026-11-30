-- Prove2me | Theorems.hex_bd.hex_a0.Thm_PositivityTheory_MbAis_DenseCurves_eq_map_symm
-- name    : PositivityTheory.MbAis.DenseCurves.eq_map_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:56:49.066638+00:00
-- url     : https://prove2.me/theorems/bda0e1fe-3669-440b-b0f9-421cf2d5bab7
-- title:
--   Dense Curves: eq map symm
-- statement:
--   The Dense Curves construction uses the eq map symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/MoriwakiBigness/MoriwakiSymmetry/EqMapSymm.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/MoriwakiBigness/MoriwakiSymmetry/EqMapSymm.lean#L14-L21

import Mathlib
import Definitions.hex_d2.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSaturatedFirstCoordinateLine
import Definitions.hex_14.hex_81.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_IntersectionNumberEqLineHeight
import Definitions.hex_db.hex_2e.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsBoundedLineHeights
import Definitions.hex_7f.hex_cf.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiSymmetry_EqMapSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open PositivityTheory PositivityTheory.MbAis PositivityTheory.MbAis.DenseCurves
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo CoverDenseAlt.Rename₂ CoverDenseAlt.HtF
open GroundTheory.Heights₂.Heights (blockIdx Cone BlockNonzero orbitIdeal ArithVariety chartMonomial)

theorem PositivityTheory.MbAis.DenseCurves.eq_map_symm {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {n : K → ℕ}
    (e : ∀ k, ι k ≃ blockIdx n k) {W : Ideal (MRing ι)} {Q : Ideal (MRing (blockIdx n))}
    (h : W.map (ren e) = Q) : W = Q.map (ren fun k ↦ (e k).symm) := by sorry
