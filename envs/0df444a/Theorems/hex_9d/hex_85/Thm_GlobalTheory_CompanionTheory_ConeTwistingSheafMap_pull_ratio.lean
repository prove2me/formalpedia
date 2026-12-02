-- Prove2me | Theorems.hex_9d.hex_85.Thm_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_pull_ratio
-- name    : GlobalTheory.CompanionTheory.ConeTwistingSheafMap.pull_ratio
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:44:14.100154+00:00
-- url     : https://prove2.me/theorems/9d8540a2-60e8-5637-ad4e-b0f71b08a1ee
-- title:
--   Cone Twisting Sheaf Map: pull ratio
-- statement:
--   The Cone Twisting Sheaf Map construction uses the pull ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsTwistingLineDataProjective.lean#L69-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsTwistingLineDataProjective.lean#L69-L85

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

theorem GlobalTheory.CompanionTheory.ConeTwistingSheafMap.pull_ratio {V : Scheme.{0}} (j k : Fin (N + 1)) (x : V ⟶ Spec (CommRingCat.of (ChartR R N j)))
    (e : ⊤ ≤ (x ≫ chart R N j) ⁻¹ᵁ (GlobalTheory.ProjSpace.chart R N j ⊓ GlobalTheory.ProjSpace.chart R N k)) :
    ((pl (x ≫ chart R N j) e (GlobalTheory.ProjSpace.ratioUnit _ j k inf_le_left inf_le_right) : (Γ(V, ⊤))ˣ) : Γ(V, ⊤)) =
      x.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (ChartR R N j))).inv.hom (ratio R N j k)) := by sorry
