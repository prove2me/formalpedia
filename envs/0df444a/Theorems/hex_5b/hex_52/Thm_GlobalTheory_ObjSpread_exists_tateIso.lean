-- Prove2me | Theorems.hex_5b.hex_52.Thm_GlobalTheory_ObjSpread_exists_tateIso
-- name    : GlobalTheory.ObjSpread.exists_tateIso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:16:13.097875+00:00
-- url     : https://prove2.me/theorems/5b524875-f4ea-5f6a-bf39-9fffd55691a6
-- title:
--   Obj Spread: exists tate Iso
-- statement:
--   The Obj Spread construction uses the exists tate Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryModuliObjectSpreadNormalDomain.lean#L153-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryModuliObjectSpreadNormalDomain.lean#L153-L196

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_3a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantConditionSpreadsFromGeometricPointStatement
import Definitions.hex_22.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelIsometryOfPointStatement
import Definitions.hex_d8.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackSelf
import Definitions.hex_de.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPELTripleOfDenseFibres
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_12.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionIsometryPrimitiveRootBijectiveModN
import Definitions.hex_40.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TateIsometryOfFiniteLevelIsometries
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryModuliObjectSpreadNormalDomain
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ee.hex_93.Thm_GlobalTheory_Ex_Arch_exists_tateIso
import Theorems.hex_09.hex_ab.Thm_GlobalTheory_Ex_Specialise_exists_tateIso
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_b1.hex_b1.Thm_GlobalTheory_UnifObj_exists_tateIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ObjSpread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {l : Geo.Tor.Level H}

theorem GlobalTheory.ObjSpread.exists_tateIso {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] (hQ : Nonempty (ℚ →+* A))
    (P : Out.PolAV (Sp A)) (act : 𝓞 E → (P.A ⟶ P.A)) (hact : ∀ a, IsMonHom (act a)) (z : A) {κ : Type}
    (lam : κ → D.La) (pt : κ → (𝟙_ (Over (Sp A)) ⟶ P.A)) {N : ℕ} (hN : 0 < N) (hz : z ^ N = 1)
    (hpt : ∀ i, pt i ^ N = 1) {K₀ : Type} [Field K₀] [IsAlgClosed K₀] (g₀ : A →+* K₀)
    (I₀ : TateIso D K₀ (Over.mk (spMap g₀) ⟶ P.A) (fun a g => g ≫ act a)
      (fun n g g' c => Out.WeilIs P.A P.L n g g' (unitOn c)))
    (h₁ : (I₀.ζ N : K₀) = g₀ z) (h₂ : ∀ i, I₀.ev N (lam i) = toUnit _ ≫ pt i)
    (K : Type) [Field K] [IsAlgClosed K] (g : A →+* K) :
    ∃ I : TateIso D K (Over.mk (spMap g) ⟶ P.A) (fun a g => g ≫ act a)
      (fun n g g' c => Out.WeilIs P.A P.L n g g' (unitOn c)),
      (I.ζ N : K) = g z ∧ ∀ i, I.ev N (lam i) = toUnit _ ≫ pt i := by sorry
