-- Prove2me | Theorems.hex_75.hex_d4.Thm_GlobalTheory_ZH_TwSec_exists_pull
-- name    : GlobalTheory.ZH.TwSec.exists_pull
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:20:56.344069+00:00
-- url     : https://prove2.me/theorems/75d4909d-4a21-456b-ae01-b0ccd4fd5072
-- title:
--   Tw Sec: exists pull
-- statement:
--   The Tw Sec construction uses the exists pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureWeightSectionToTwistedPolarisationPower.lean#L155-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureWeightSectionToTwistedPolarisationPower.lean#L155-L169

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TwSec
variable {X Y Z : Scheme.{0}} {I I' : Type}
variable {W : I → X.Opens} {W' : I' → X.Opens} {c c₁ : ∀ y : X, I → I → (X.presheaf.stalk y)ˣ}
  {c' : ∀ y : X, I' → I' → (X.presheaf.stalk y)ˣ}

theorem GlobalTheory.ZH.TwSec.exists_pull {Y' : Scheme.{0}} (L : LB X) {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (ψ : K → (Y' ⟶ X)) (ε : K → ℤ)
    (h : Y' ⟶ Y) (e : ∀ k, ψ k = h ≫ φ k) (s : LB.Sec (LB.LinComb L φ ε)) : ∃ s' : LB.Sec (LB.LinComb L ψ ε),
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (j : K → L.ι), r z ∈ LB.wchart L ψ j →
        gs r z (LB.wchart L ψ j) (s'.f j) = gs (r ≫ h) z (LB.wchart L φ j) (s.f j) := by sorry
