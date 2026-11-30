-- Prove2me | Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move
-- name    : GlobalTheory.ZH.TwSec.Fam.move
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:41:57.910801+00:00
-- url     : https://prove2.me/theorems/c54eddf8-751c-4452-a450-96934839569b
-- title:
--   Fam: move
-- statement:
--   The Fam construction uses the move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureWeightSectionToTwistedPolarisationPower.lean#L72-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PureWeightSectionToTwistedPolarisationPower.lean#L72-L101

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

theorem GlobalTheory.ZH.TwSec.Fam.move {a : ∀ i, Γ(X, W i)} (ha : Fam W c a) (cov : ∀ y, ∃ i, y ∈ W i)
    (one : ∀ y i, y ∈ W' i → c' y i i = 1)
    (h : Cob (fun p : I' × I => W' p.1 ⊓ W p.2) (fun y p q => c' y p.1 q.1 * (c y p.2 q.2)⁻¹)) :
    ∃ b : ∀ i, Γ(X, W' i), Fam W' c' b ∧ ∀ y i j, y ∈ W' i → y ∈ W j →
      ∃ u : (X.presheaf.stalk y)ˣ, gs (𝟙 X) y (W' i) (b i) = u.val * gs (𝟙 X) y (W j) (a j) := by sorry
