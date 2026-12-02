-- Prove2me | Theorems.hex_87.hex_8f.Thm_GlobalTheory_T_chart_union_le_site
-- name    : GlobalTheory.T.chart_union_le_site
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:45:46.839759+00:00
-- url     : https://prove2.me/theorems/878f61a8-37c2-5433-9640-b6b619db4fa1
-- title:
--   T: chart union le site
-- statement:
--   The T construction uses the chart union le site property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartUnionLeSiteStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartUnionLeSiteStatement.lean#L8-L10

import Mathlib
import Definitions.hex_13.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartUnionLeSite
import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_e5.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartUnionLeSiteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chart_union_le_site : ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (D : E.LineData X) {N m : ℕ}
    (i : X ⟶ PSpace K N) (y : Fin m → MvPolynomial (Fin (N + 1)) K) (s : ℕ), IsTautologicalLineAt D N i → wU q i y s ≤ KS q s (𝒱D D) := by sorry
