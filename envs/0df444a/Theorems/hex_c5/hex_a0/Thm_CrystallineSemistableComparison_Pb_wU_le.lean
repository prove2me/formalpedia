-- Prove2me | Theorems.hex_c5.hex_a0.Thm_CrystallineSemistableComparison_Pb_wU_le
-- name    : CrystallineSemistableComparison.Pb.wU_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:08:56.436745+00:00
-- url     : https://prove2.me/theorems/c5a088cd-e7e3-5828-b5a4-7daa45869a13
-- title:
--   Pb: w U le
-- statement:
--   The Pb construction uses the w U le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/WchCover.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/WchCover.lean#L25-L26

import Mathlib
import Definitions.hex_91.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartOpenMemCoverOfO1Statement
import Definitions.hex_81.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartPropertyPropagatesStatement
import Definitions.hex_e5.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartUnionLeSiteStatement
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartRestrictPullBijectiveStatement
import Definitions.hex_e0.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningFiltrationIsFilStatement
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_59.hex_a3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_WchCover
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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb

theorem CrystallineSemistableComparison.Pb.wU_le : ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (D : E.LineData X) {N m : ℕ}
    (i : X ⟶ PSpace K N) (y : Fin m → MvPolynomial (Fin (N + 1)) K) (s : ℕ), IsTautologicalLineAt D N i → wU q i y s ≤ KS q s (𝒱D D) := by sorry
