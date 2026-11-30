-- Prove2me | Theorems.hex_5a.hex_c0.Thm_GlobalTheory_DeRham_evalAt_pull
-- name    : GlobalTheory.DeRham.evalAt_pull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:42:34.62213+00:00
-- url     : https://prove2.me/theorems/5ac00b21-9344-5f34-b9e3-729af212f7f3
-- title:
--   De Rham: eval At pull
-- statement:
--   The De Rham construction uses the eval At pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsKSValueOneOfRetraction.lean#L776-L783
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsKSValueOneOfRetraction.lean#L776-L783

import Mathlib
import Definitions.hex_3b.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CrystallineConnectionFormCoboundaryZero
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.GrpTangent GlobalTheory.CatCoh GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {I : Ideal R} {I' : Ideal R'}
  {I'' : Ideal R''} {S S' S'' : Scheme.{0}}

theorem GlobalTheory.DeRham.evalAt_pull {X X' : Scheme.{0}} (φ : X' ⟶ X) {B : Type} [CommRing B] (x : Sp B ⟶ X')
    {U : X.Opens} {V : X'.Opens} (hV : V ≤ φ ⁻¹ᵁ U) (h : ⊤ ≤ (x ≫ φ) ⁻¹ᵁ U) (h' : ⊤ ≤ x ⁻¹ᵁ V)
    (f : Γ(X, U)ˣ) : evalAt (x ≫ φ) U h f.val = evalAt x V h' (res hV (pullU φ U f)).val := by sorry
