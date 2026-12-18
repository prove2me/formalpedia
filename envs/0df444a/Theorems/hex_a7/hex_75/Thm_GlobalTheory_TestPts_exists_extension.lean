-- Prove2me | Theorems.hex_a7.hex_75.Thm_GlobalTheory_TestPts_exists_extension
-- name    : GlobalTheory.TestPts.exists_extension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:12:59.964871+00:00
-- url     : https://prove2.me/theorems/a775958a-a961-5ed9-b2b3-727cd7ac62b5
-- title:
--   Test Pts: exists extension
-- statement:
--   The Test Pts construction uses the exists extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfMaximal.lean#L72-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfMaximal.lean#L72-L150

import Mathlib
import Definitions.hex_f4.hex_66.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsChartOfMaximal
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_a5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfMaximal
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_35.hex_33.Thm_GlobalTheory_CentredPlace_exists_extension
import Theorems.hex_d1.hex_31.Thm_GlobalTheory_CompFun_exists_extension
import Theorems.hex_fc.hex_fa.Thm_GlobalTheory_DivisibleUnits_exists_extension
import Theorems.hex_12.hex_ec.Thm_GlobalTheory_Exist_FlagBaseChange_exists_extension
import Theorems.hex_48.hex_a4.Thm_GlobalTheory_ExtLB_exists_extension
import Theorems.hex_2d.hex_73.Thm_GlobalTheory_FamSiegel_exists_extension
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_GenericExt_exists_extension
import Theorems.hex_89.hex_55.Thm_GlobalTheory_HomIntegral_exists_extension
import Theorems.hex_b9.hex_71.Thm_GlobalTheory_LN_ArcExtends_exists_extension
import Theorems.hex_12.hex_74.Thm_GlobalTheory_NeutralLevel_exists_extension
import Theorems.hex_c3.hex_1b.Thm_GlobalTheory_NormalCubeExt_exists_extension
import Theorems.hex_09.hex_31.Thm_GlobalTheory_PowerExtensionEvaluation_exists_extension
import Theorems.hex_70.hex_e3.Thm_GlobalTheory_PrimSec_exists_extension
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_5f.hex_a8.Thm_GlobalTheory_ShFam_Pad_GenId_exists_extension
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c5.hex_cd.Thm_GlobalTheory_Specialise_exists_extension
import Theorems.hex_d9.hex_68.Thm_GlobalTheory_SpreadLevel_exists_extension
import Theorems.hex_27.hex_fd.Thm_GlobalTheory_TorusConst_exists_extension
import Theorems.hex_db.hex_f6.Thm_GlobalTheory_TorusExtBaseChange_exists_extension
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_18.hex_5c.Thm_GlobalTheory_ZM_GenericDim_exists_extension
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.FieldPtGlue GlobalTheory.ShFam.Pad.Pull GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.TestPts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z : LocM.Mdl Y i₀}

theorem GlobalTheory.TestPts.exists_extension (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) [IsDiscreteValuationRing (Z.i.c.V W)]
    {B : Vert.Model (Z.i.c.V W)} (hN : GlobalTheory.IsNormalScheme B.X) (h : B.X ⟶ Z.X)
    (hopn : ∀ η : B.X, (∀ y : B.X, y ⤳ η → y = η) → h η ∈ Z.opn) {U : B.X.Opens}
    (f : ∀ a, Γ(B.X, h ⁻¹ᵁ (Z.U a).1 ⊓ U))
    (hf : ∀ (k : Type) [Field k] (w : Sp k ⟶ B.X) a a', ⊤ ≤ w ⁻¹ᵁ (h ⁻¹ᵁ (Z.U a).1) →
      ⊤ ≤ w ⁻¹ᵁ (h ⁻¹ᵁ (Z.U a').1) → ⊤ ≤ w ⁻¹ᵁ U → valF w _ (f a) = valF w _ (f a'))
    (hb : ∀ (y : Z.Pt) (w : Sp ↥(intO ↥y.C.S) ⟶ B.X), w ≫ h = y.z → ∀ a, ⊤ ≤ y.gen ⁻¹ᵁ (Z.U a).1 →
      ⊤ ≤ w ⁻¹ᵁ U → ‖valF (spMap (intO ↥y.C.S).subtype ≫ w) _ (f a)‖ ≤ 1)
    {x : B.X} (hx : x ∈ U) (hpx : (p : B.X.residueField x) = 0) :
    ∃ (V : B.X.Opens) (t : Γ(B.X, V)), x ∈ V ∧ V ≤ U ∧ ∀ (k : Type) [Field k] (w : Sp k ⟶ B.X) a,
      ⊤ ≤ w ⁻¹ᵁ (h ⁻¹ᵁ (Z.U a).1) → ⊤ ≤ w ⁻¹ᵁ V → valF w V t = valF w _ (f a) := by sorry
