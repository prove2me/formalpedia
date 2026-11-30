-- Prove2me | Theorems.hex_cb.hex_c8.Thm_GlobalTheory_KS_AdjDlog_pbT_g_transl
-- name    : GlobalTheory.KS.AdjDlog.pbT_g_transl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:27:14.640864+00:00
-- url     : https://prove2.me/theorems/cbc854aa-b44b-5a8d-a6f1-1211777e03d2
-- title:
--   Adj Dlog: pb T g transl
-- statement:
--   The Adj Dlog construction uses the pb T g transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/CohomologyLogDerivativeAdjointEndomorphisms.lean#L382-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/CohomologyLogDerivativeAdjointEndomorphisms.lean#L382-L400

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
omit [IsCommMonObj A]

theorem GlobalTheory.KS.AdjDlog.pbT_g_transl {X : Scheme.{0}} (m : A.left ⟶ X) (L : LB X) {v : epsR K ⟶ A} (hv : IsTangent v) {dd}
    (hd : IsInvDer v dd) (f : A ⟶ A) (i i' : L.ι) (c : Γ(A.left, m ⁻¹ᵁ L.U i ⊓ m ⁻¹ᵁ L.U i'))
    (hc : pbT m (L.g i i').val (m ⁻¹ᵁ L.U i ⊓ m ⁻¹ᵁ L.U i') * c =
      dd _ (pbT m (L.g i i').val (m ⁻¹ᵁ L.U i ⊓ m ⁻¹ᵁ L.U i')))
    (O : A.left.Opens) (h : O ≤ f.left ⁻¹ᵁ (m ⁻¹ᵁ L.U i ⊓ m ⁻¹ᵁ L.U i')) :
    ∃ G : Γ(A.left, O), IsUnit G ∧
      pbT ((snd (epsR K) A ≫ f).left ≫ m) (L.g i i').val ((snd (epsR K) A).left ⁻¹ᵁ O) =
        ((snd (epsR K) A).left.app O).hom G ∧
      pbT (((fst (epsR K) A ≫ v) * (snd (epsR K) A ≫ f)).left ≫ m) (L.g i i').val ((snd (epsR K) A).left ⁻¹ᵁ O) =
        ((snd (epsR K) A).left.app O).hom G + eF A _ * ((snd (epsR K) A).left.app O).hom (G * pbT f.left c O) := by sorry
