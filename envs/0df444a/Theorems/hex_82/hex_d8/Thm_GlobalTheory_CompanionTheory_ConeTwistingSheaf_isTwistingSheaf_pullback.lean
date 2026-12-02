-- Prove2me | Theorems.hex_82.hex_d8.Thm_GlobalTheory_CompanionTheory_ConeTwistingSheaf_isTwistingSheaf_pullback
-- name    : GlobalTheory.CompanionTheory.ConeTwistingSheaf.isTwistingSheaf_pullback
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:39:05.468153+00:00
-- url     : https://prove2.me/theorems/82d8dddc-00cf-521c-b3c0-74427abf05ae
-- title:
--   Cone Twisting Sheaf: is Twisting Sheaf pullback
-- statement:
--   The Cone Twisting Sheaf construction uses the is Twisting Sheaf pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistingSheafBaseChange.lean#L37-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistingSheafBaseChange.lean#L37-L88

import Mathlib
import Definitions.hex_2e.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsTautologicalLineAt
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_a6.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistingSheafBaseChange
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeTwistingSheaf
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GlobalTheory.CompanionTheory.ConeTwistingSheaf.isTwistingSheaf_pullback {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') {X : Scheme.{0}} (p : X ⟶ Sp R)
    (D : E.LineData X) (hO : IsTautologicalLine p D) :
    IsTautologicalLine (pullback.snd p (spMap φ)) (D.pb (pullback.fst p (spMap φ))) := by sorry
