-- Prove2me | Theorems.hex_5f.hex_15.Thm_CrystallineSemistableComparison_Pb_finiteType_affine
-- name    : CrystallineSemistableComparison.Pb.finiteType_affine
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:00:45.080763+00:00
-- url     : https://prove2.me/theorems/5f1570c9-bd51-408e-84b8-d9cd7dd0b185
-- title:
--   Pb: finite Type affine
-- statement:
--   The Pb construction uses the finite Type affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/IsAffineOpenPreimage.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/IsAffineOpenPreimage.lean#L66-L70

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_60.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicOpenEvalSurjectiveStatement
import Definitions.hex_cd.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicOpensCoverOfFiniteStatement
import Definitions.hex_c9.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineOpenFiniteTypeStatement
import Definitions.hex_b5.hex_dc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsAffineOpenPreimage
import Theorems.hex_b9.hex_1e.Thm_GlobalTheory_CompanionTheory_GeoFT_finiteType_affine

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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ} (i : X ⟶ PSpace K N)

theorem CrystallineSemistableComparison.Pb.finiteType_affine (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] {W : X.Opens}
    (hW : IsAffineOpen W) : letI := (strV q W).toAlgebra; Algebra.FiniteType K Γ(X, W) := by sorry
