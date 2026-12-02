-- Prove2me | Theorems.hex_ca.hex_20.Thm_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_chart_appLE
-- name    : GlobalTheory.CompanionTheory.ConeTwistingSheafMap.chart_appLE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:44:13.752941+00:00
-- url     : https://prove2.me/theorems/ca207a4a-fac5-55e7-8ed5-af9b79c2889e
-- title:
--   Cone Twisting Sheaf Map: chart app LE
-- statement:
--   The Cone Twisting Sheaf Map construction uses the chart app LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsTwistingLineDataProjective.lean#L35-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsTwistingLineDataProjective.lean#L35-L59

import Mathlib
import Definitions.hex_2e.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsTautologicalLineAt
import Definitions.hex_a1.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLineDataTwistingSheaf
import Definitions.hex_eb.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTwistingLineDataProjective
import Theorems.hex_6b.hex_a3.Thm_GlobalTheory_CompanionTheory_LineCech_isLB_pullC
import Theorems.hex_d2.hex_5f.Thm_GlobalTheory_CompanionTheory_LineCech_uc_of_charts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CompanionTheory.LineCech (pl pl_pl pl_congr pullC isLB_pullC toLine uc uc_of_charts fc Yc ι_fc)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeTwistingSheafMap
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] {N : ℕ}

theorem GlobalTheory.CompanionTheory.ConeTwistingSheafMap.chart_appLE (j : Fin (N + 1)) (y : ChartR R N j) (e) :
    ((chart R N j).appLE (GlobalTheory.ProjSpace.chart R N j) ⊤ e).hom
      ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X j)).hom y) =
      (Scheme.ΓSpecIso (CommRingCat.of (ChartR R N j))).inv.hom y := by sorry
