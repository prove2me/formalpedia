-- Prove2me | Theorems.hex_6f.hex_c7.Thm_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_uc_congr
-- name    : GlobalTheory.CompanionTheory.ConeTwistingSheafMap.uc_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:44:13.779955+00:00
-- url     : https://prove2.me/theorems/6fc760d0-9e20-5748-9993-d140b6a77a3a
-- title:
--   Cone Twisting Sheaf Map: uc congr
-- statement:
--   The Cone Twisting Sheaf Map construction uses the uc congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsTwistingLineDataProjective.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsTwistingLineDataProjective.lean#L97-L100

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

theorem GlobalTheory.CompanionTheory.ConeTwistingSheafMap.uc_congr {X V : Scheme.{0}} {L : ReciprocityTheory.ChartRestriction.G.Semi.LB X} {a a' b b' : V ⟶ Yc L} (ha : a = a') (hb : b = b')
    (h : a ≫ fc L = b ≫ fc L) (h' : a' ≫ fc L = b' ≫ fc L) : uc h = uc h' := by sorry
