-- Prove2me | Theorems.hex_5f.hex_84.Thm_CrystallineSemistableComparison_Pb_exists_frac_basicOpen
-- name    : CrystallineSemistableComparison.Pb.exists_frac_basicOpen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:58:12.954069+00:00
-- url     : https://prove2.me/theorems/5f84ed50-d297-58d4-8154-a9c4fc16d379
-- title:
--   Pb: exists frac basic Open
-- statement:
--   The Pb construction uses the exists frac basic Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/ExistsCoordBasicOpen.lean#L42-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/ExistsCoordBasicOpen.lean#L42-L55

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_bd.hex_1c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ExistsEtaleAwayPf
import Definitions.hex_88.hex_d5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsIntegralOfSmoothPf
import Definitions.hex_2e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordsOfEtaleBasicOpenStatement
import Definitions.hex_ba.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordDimEqRelativeDimStatement
import Definitions.hex_98.hex_2d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ExistsCoordBasicOpen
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

theorem CrystallineSemistableComparison.Pb.exists_frac_basicOpen {X : Scheme.{0}} {W : X.Opens} (hW : IsAffineOpen W) (g : Γ(X, W))
    (hne : (X.basicOpen g : Set X).Nonempty) :
    ∀ r : Γ(X, X.basicOpen g), ∃ b ∈ Set.range (resO (X.basicOpen_le g)), ∃ b' ∈ Set.range (resO (X.basicOpen_le g)),
      b' ≠ 0 ∧ r * b' = b := by sorry
