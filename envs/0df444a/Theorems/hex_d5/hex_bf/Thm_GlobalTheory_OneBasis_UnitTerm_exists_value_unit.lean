-- Prove2me | Theorems.hex_d5.hex_bf.Thm_GlobalTheory_OneBasis_UnitTerm_exists_value_unit
-- name    : GlobalTheory.OneBasis.UnitTerm.exists_value_unit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:45:57.979904+00:00
-- url     : https://prove2.me/theorems/d5bf006a-c1e3-5a15-8eb4-1c352731e6fa
-- title:
--   Unit Term: exists value unit
-- statement:
--   The Unit Term construction uses the exists value unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTorsionPointPrimitiveComponentValuationZer.lean#L108-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTorsionPointPrimitiveComponentValuationZer.lean#L108-L142

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_d8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorsionLift
import Definitions.hex_82.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTerms
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamCoefVal
import Definitions.hex_e3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtOntoDivisibleKernel
import Definitions.hex_83.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingHenselianAndSmoothPointsLift
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseTorsionAndEqOne
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_06.hex_23.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TwistBaseChangeOfFinrankSectionsOne
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_c1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPointPrimitiveComponentValuationZer
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.UnitTerm
open TWM TWO
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V} (hϖ : Irreducible ϖ)
  {D : DegData V (maximalIdeal V)}
  {F : Type} [Field F] [Algebra (FractionRing V) F] {v : AddValuation F (WithTop ℚ)} (hv : ValOver ϖ F v)

theorem GlobalTheory.OneBasis.UnitTerm.exists_value_unit {k : ℕ} {α : D.toPre.X} {m : ℕ} (b : Fin m → D.toPre.SecB k α) (a : Fin m → Ov v)
    (x : TO hϖ hv ⟶ D.toPre.P.A)
    (hu : ∀ (z : Spec (CommRingCat.of (ResidueField (Ov v)))) J, Good D.toPre.P.L z J →
      IsUnit (∑ i, gs (𝟙 _) z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of (ResidueField (Ov v)))).inv.hom (residue _ (a i))) *
        sval (b i) (Spec.map (CommRingCat.ofHom (residue (Ov v))) ≫ x.left) z J)) :
    ∃ G₀ : LB.Gen (LB.LinComb D.toPre.P.L (fun i => x.left ≫ DegPre.famφB D.toPre α i) (DegPre.famε k)), G₀.IsGen ∧
      ∃ c : F, v c = 0 ∧ ∀ (z : (TF (R := V) F).left) J, Good D.toPre.P.L z J →
        ∑ i, GlobalTheory.UT.cst F z (a i) * sval (b i) (ιS hϖ hv ≫ x).left z J =
          GlobalTheory.UT.cst F z c * (val G₀ (ιS hϖ hv).left z J).val := by sorry
