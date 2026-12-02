-- Prove2me | Theorems.hex_5b.hex_6e.Thm_P2M_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_comp___fc_7b7e50ba2409
-- name    : P2M_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_comp___fc_7b7e50ba2409
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:44:09.583676+00:00
-- url     : https://prove2.me/theorems/5b6e3ed9-3a71-57fb-96c7-ee4f758d818c
-- title:
--   P2 M Global Theory Companion Theory Cone Twisting Sheaf Map comp   fc 7b7e50ba2409: P2 M Global Theory Companion Theory Cone Twisting Sheaf Map comp   fc 7b7e50ba2409
-- statement:
--   The P2 M Global Theory Companion Theory Cone Twisting Sheaf Map comp   fc 7b7e50ba2409 construction uses the P2 M Global Theory Companion Theory Cone Twisting Sheaf Map comp   fc 7b7e50ba2409 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsTwistingLineDataProjective.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsTwistingLineDataProjective.lean#L65-L67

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

theorem P2M_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_comp___fc_7b7e50ba2409 {X W : Scheme.{0}} (L : ReciprocityTheory.ChartRestriction.G.Semi.LB X) (l : L.ι) (c : W ⟶ (L.U l).toScheme) :
    (c ≫ Sigma.ι (fun i => (L.U i).toScheme) l) ≫ fc L = c ≫ (L.U l).ι := by sorry

alias «GlobalTheory».«CompanionTheory».«ConeTwistingSheafMap».«comp_ι_fc» := P2M_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_comp___fc_7b7e50ba2409
