-- Prove2me | Theorems.hex_b1.hex_05.Thm_GlobalTheory_KS_AdjDlog_exists_units_thick
-- name    : GlobalTheory.KS.AdjDlog.exists_units_thick
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:19:47.686926+00:00
-- url     : https://prove2.me/theorems/b1054739-048e-44e7-a2eb-1a874bbab19c
-- title:
--   Adj Dlog: exists units thick
-- statement:
--   The Adj Dlog construction uses the exists units thick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/CohomologyLogDerivativeAdjointEndomorphisms.lean#L312-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/CohomologyLogDerivativeAdjointEndomorphisms.lean#L312-L378

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_6b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsAlongGroupHom
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_0d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CohomologyLogDerivativeAdjointEndomorphisms
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.AdjDlog
variable {K : Type} [Field K] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A]

theorem GlobalTheory.KS.AdjDlog.exists_units_thick {X : Scheme.{0}} (m : A.left ⟶ X) {L : LB X} (hL : L.IsLB) (M : LB A.left) (hM : M.IsLB)
    (hML : LBIso M (L.pull m)) (f f' : A ⟶ A) [IsMonHom f] [IsMonHom f'] {v : epsR K ⟶ A} (hv : IsTangent v)
    (H : LBIso (cubeLB A ![fst A A ≫ f, snd A A] M) (cubeLB A ![fst A A, snd A A ≫ f'] M)) :
    ∃ W : ∀ i k, Γ((epsR K ⊗ A).left, (snd (epsR K) A).left ⁻¹ᵁ (m ⁻¹ᵁ L.U i) ⊓
        (snd (epsR K) A).left ⁻¹ᵁ (f.left ⁻¹ᵁ m ⁻¹ᵁ L.U k))ˣ,
      ∀ i k i' k' (O : (epsR K ⊗ A).left.Opens),
        O ≤ (snd (epsR K) A).left ⁻¹ᵁ (m ⁻¹ᵁ L.U i) ⊓ (snd (epsR K) A).left ⁻¹ᵁ (f.left ⁻¹ᵁ m ⁻¹ᵁ L.U k) →
        O ≤ (snd (epsR K) A).left ⁻¹ᵁ (m ⁻¹ᵁ L.U i') ⊓ (snd (epsR K) A).left ⁻¹ᵁ (f.left ⁻¹ᵁ m ⁻¹ᵁ L.U k') →
      rsT (W i k).val O * pbT ((snd (epsR K) A ≫ 𝟙 A).left ≫ m) (L.g i i').val O *
          pbT (((fst (epsR K) A ≫ v) * (snd (epsR K) A ≫ f)).left ≫ m) (L.g k k').val O =
        pbT (((fst (epsR K) A ≫ v ≫ f') * (snd (epsR K) A ≫ 𝟙 A)).left ≫ m) (L.g i i').val O *
          pbT ((snd (epsR K) A ≫ f).left ≫ m) (L.g k k').val O * rsT (W i' k').val O := by sorry
