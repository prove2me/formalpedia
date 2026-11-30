-- Prove2me | Theorems.hex_a2.hex_2b.Thm_CrystallineSemistableComparison_Pb_exists_coord_basicOpen
-- name    : CrystallineSemistableComparison.Pb.exists_coord_basicOpen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:59:51.19802+00:00
-- url     : https://prove2.me/theorems/a22be093-b606-5b98-b313-7cb3ac9cb40b
-- title:
--   Pb: exists coord basic Open
-- statement:
--   The Pb construction uses the exists coord basic Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/ExistsCoordBasicOpen.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/ExistsCoordBasicOpen.lean#L30-L36

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_bd.hex_1c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ExistsEtaleAwayPf
import Definitions.hex_88.hex_d5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsIntegralOfSmoothPf
import Definitions.hex_2e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordsOfEtaleBasicOpenStatement
import Definitions.hex_ba.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordDimEqRelativeDimStatement
import Definitions.hex_98.hex_2d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ExistsCoordBasicOpen
import Theorems.hex_be.hex_51.Thm_GlobalTheory_CompanionTheory_GeoCoord_exists_coord_basicOpen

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

theorem CrystallineSemistableComparison.Pb.exists_coord_basicOpen {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    {W : X.Opens} (hW : IsAffineOpen W) (g : Γ(X, W)) {d : ℕ} (s : Fin d → Γ(X, W)) :
    letI := (strV q W).toAlgebra
    (MvPolynomial.eval₂Hom (algebraMap K (Localization.Away g))
      (fun k => algebraMap Γ(X, W) (Localization.Away g) (s k)) : MvPolynomial (Fin d) K →+* Localization.Away g).Etale →
    ∃ c : Coord q (X.basicOpen g) d, ∀ k, c.t k = resO (X.basicOpen_le g) (s k) := by sorry
