-- Prove2me | Theorems.hex_ad.hex_f7.Thm_GlobalTheory_LatModel_sz_period_of_tangent
-- name    : GlobalTheory.LatModel.sz_period_of_tangent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:44:47.550019+00:00
-- url     : https://prove2.me/theorems/adf7e7a8-8174-598f-9462-d04e26cca8e7
-- title:
--   Lat Model: sz period of tangent
-- statement:
--   The Lat Model construction uses the sz period of tangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SzPeriodsOfTangent.lean#L26-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SzPeriodsOfTangent.lean#L26-L38

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_f2.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateOrderData
import Definitions.hex_3f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPlaceRing
import Definitions.hex_eb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityRamifiedOfExpansion
import Definitions.hex_83.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SzPeriodsOfTangent
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatModel
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals c_vp cE_vp a0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatModel
variable {E : Type} [Field E] [NumberField E] {I : Type} {𝔠 : FracId (FR E)} {R : Subring ℂ}

theorem GlobalTheory.LatModel.sz_period_of_tangent {l : ℕ} [Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]} {φ : I → E →+* ℂ} {L : Set E}
    {X₀ : Obj (FR E) 𝔠 (Sp R)} {X : Obj (FR E) 𝔠 (Sp ℂ)} {U : Unif φ L 0 X} {p : X.A.left ⟶ X₀.A.left} {i : I}
    {e : X₀.Lie →ₗ[R] R} {a Ω : ℂ} {r : ℝ} (hR : IsPlaceRing E l lam R) (he : IsPeriodGen X₀ U p i e a)
    {v : X₀.Lie} {v' : X.Lie} {W : Fin (Module.finrank ℚ (FR E)) → ℂ} (hv : Obj.LieCorr R.subtype p v v')
    (hW : U.u.IsDiff W v'.hom) (hW0 : W (U.e.symm i) ≠ 0) (hs : Sz l lam r ((W (U.e.symm i) * Ω)⁻¹)) :
    Sz l lam r (a / Ω) := by sorry
