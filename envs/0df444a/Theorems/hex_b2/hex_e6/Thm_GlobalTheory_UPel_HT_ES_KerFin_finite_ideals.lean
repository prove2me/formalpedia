-- Prove2me | Theorems.hex_b2.hex_e6.Thm_GlobalTheory_UPel_HT_ES_KerFin_finite_ideals
-- name    : GlobalTheory.UPel.HT.ES.KerFin.finite_ideals
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T03:49:01.730709+00:00
-- url     : https://prove2.me/theorems/b2e6064d-57b9-58e5-9152-07ea31cf3231
-- title:
--   Ker Fin: finite ideals
-- statement:
--   The Ker Fin construction uses the finite ideals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteKernelsPIsogeniesHarrisTaylorCharP.lean#L22-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteKernelsPIsogeniesHarrisTaylorCharP.lean#L22-L138

import Mathlib
import Definitions.hex_60.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvcPowRight
import Definitions.hex_41.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqOfPointsOfGerm
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionExtOfApplyEq
import Definitions.hex_91.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealFactorIff
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealPowLe
import Definitions.hex_ab.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomEqOfCompEqId
import Definitions.hex_cd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFixLine
import Definitions.hex_99.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingFiniteIdealsOfMaximalIdealPrincipalNilp
import Definitions.hex_b5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapMemMaximalIdealIff
import Definitions.hex_8d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsogenyOfDegreeIntActionHarrisTaylor
import Definitions.hex_a2.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentCoordsBaseChangeSmoothCommGroup
import Definitions.hex_d4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteKernelsPIsogeniesHarrisTaylorCharP
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES GlobalTheory.IwLevel
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES GlobalTheory.UPel.HT.ES.KerFin

theorem GlobalTheory.UPel.HT.ES.KerFin.finite_ideals {k : Type} [Field k] [IsAlgClosed k] {A B₁ : Over (Sp k)} [GrpObj A] [IsCommMonObj A]
    [GrpObj B₁] (hA : IsAbelianScheme A) (π₀ : A ⟶ A) [IsMonHom π₀] {d : ℕ} (hd : IsIsogDeg π₀ d) (g : A ⟶ B₁)
    (hline : ∀ v₁ v₂ : epsR k ⟶ A, IsTangent v₁ → IsTangent v₂ → v₁ ≫ g = 1 → v₂ ≫ g = 1 →
      ∃ c : k, v₁.left = spMap (epsScaleR c) ≫ v₂.left ∨ v₂.left = spMap (epsScaleR c) ≫ v₁.left)
    (x₀ : A.left) (hx₀ : x₀ ∈ Set.range (η[A]).left.base) (J₁ Je : Ideal (A.left.presheaf.stalk x₀))
    (hJ₁ : ∀ (R' : Type) [CommRing R'] (ψ : A.left.presheaf.stalk x₀ →+* R'),
      KerDet.InK π₀ (Spec.map (CommRingCat.ofHom ψ) ≫ A.left.fromSpecStalk x₀) ↔ J₁ ≤ RingHom.ker ψ)
    (hJe : ∀ (R' : Type) [CommRing R'] (ψ : A.left.presheaf.stalk x₀ →+* R'),
      KerDet.InK g (Spec.map (CommRingCat.ofHom ψ) ≫ A.left.fromSpecStalk x₀) ↔ Je ≤ RingHom.ker ψ) :
    Set.Finite {I | J₁ ⊔ Je ≤ I} := by sorry
