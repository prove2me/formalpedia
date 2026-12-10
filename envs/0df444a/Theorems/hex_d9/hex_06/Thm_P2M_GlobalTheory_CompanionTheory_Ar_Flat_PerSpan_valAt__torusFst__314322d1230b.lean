-- Prove2me | Theorems.hex_d9.hex_06.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_PerSpan_valAt__torusFst__314322d1230b
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_PerSpan_valAt__torusFst__314322d1230b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:39:36.999614+00:00
-- url     : https://prove2.me/theorems/d906d2a5-22e3-5052-aa9a-6fec612eefd9
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Per Span val At  torus Fst  314322d1230b: P2 M Global Theory Companion Theory Ar Flat Per Span val At  torus Fst  314322d1230b
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Per Span val At  torus Fst  314322d1230b construction uses the P2 M Global Theory Companion Theory Ar Flat Per Span val At  torus Fst  314322d1230b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodLatticeSpans.lean#L281-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodLatticeSpans.lean#L281-L284

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_39.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExponentialSurjectiveSemiabelianStatement
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_04.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSymmetricVeryAmple
import Definitions.hex_90.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionPointsDivisible
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToOfComponents
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_ef.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodLatticeSpans
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory.Points
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.PerSpan
variable {X : Type} [AddCommGroup X] {d : ℕ} (β : Module.Basis (Fin d) ℤ X)

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_PerSpan_valAt__torusFst__314322d1230b (t : 𝟙_ (Over (Sp ℂ)) ⟶ splitTorus (Sp ℂ) X) (α : torusRing ZU X) :
    valAt' (t.left ≫ pullback.fst (splitTorusAff ZU X).hom (toZ (Sp ℂ))) ⊤
      ((Scheme.ΓSpecIso (torusRing ZU X)).inv.hom α) = gammaEquiv ((Rosenlicht.coord t).hom α) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«PerSpan».«valAt'_torusFst'» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_PerSpan_valAt__torusFst__314322d1230b
