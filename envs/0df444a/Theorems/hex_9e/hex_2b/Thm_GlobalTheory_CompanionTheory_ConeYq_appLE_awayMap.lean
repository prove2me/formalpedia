-- Prove2me | Theorems.hex_9e.hex_2b.Thm_GlobalTheory_CompanionTheory_ConeYq_appLE_awayMap
-- name    : GlobalTheory.CompanionTheory.ConeYq.appLE_awayMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:41:16.417905+00:00
-- url     : https://prove2.me/theorems/9e2b51ad-ff24-5e49-90d5-f11f97bf15f0
-- title:
--   Cone Yq: app LE away Map
-- statement:
--   The Cone Yq construction uses the app LE away Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousRatioCocycle.lean#L46-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousRatioCocycle.lean#L46-L58

import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_c3.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousRatioCocycle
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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeYq

theorem GlobalTheory.CompanionTheory.ConeYq.appLE_awayMap {K : Type} [Field K] {X : Scheme.{0}} {N e : ℕ} (i : X ⟶ PSpace K N)
    {f g x : MvPolynomial (Fin (N + 1)) K}
    (hg : g ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K e) (hx : x = f * g) (W : X.Opens)
    (hW : W ≤ i ⁻¹ᵁ Proj.basicOpen _ x) (hW' : W ≤ i ⁻¹ᵁ Proj.basicOpen _ f)
    (u : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) f) :
    (i.appLE _ W hW').hom ((Proj.awayToSection _ f).hom u) =
      (i.appLE _ W hW).hom ((Proj.awayToSection _ x).hom
        (HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) hg hx u)) := by sorry
