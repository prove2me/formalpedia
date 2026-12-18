-- Prove2me | Theorems.hex_71.hex_3d.Thm_GlobalTheory_UPel_HT_ES_KerFin_finite_subgroups
-- name    : GlobalTheory.UPel.HT.ES.KerFin.finite_subgroups
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T03:49:47.64146+00:00
-- url     : https://prove2.me/theorems/713d80e3-e045-547a-b433-d96439963818
-- title:
--   Ker Fin: finite subgroups
-- statement:
--   The Ker Fin construction uses the finite subgroups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteKernelsPIsogeniesHarrisTaylorCharP.lean#L150-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteKernelsPIsogeniesHarrisTaylorCharP.lean#L150-L207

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
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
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

theorem GlobalTheory.UPel.HT.ES.KerFin.finite_subgroups {k : Type} [Field k] [IsAlgClosed k] {A B₁ : Over (Sp k)} [GrpObj A] [IsCommMonObj A]
    [GrpObj B₁] (hA : IsAbelianScheme A) (hB₁ : IsAbelianScheme B₁) (π₀ : A ⟶ A) [IsMonHom π₀] {d : ℕ}
    (hd : IsIsogDeg π₀ d) (g : A ⟶ B₁) [IsMonHom g]
    (hline : ∀ v₁ v₂ : epsR k ⟶ A, IsTangent v₁ → IsTangent v₂ → v₁ ≫ g = 1 → v₂ ≫ g = 1 →
      ∃ c : k, v₁.left = spMap (epsScaleR c) ≫ v₂.left ∨ v₂.left = spMap (epsScaleR c) ≫ v₁.left) :
    Set.Finite {P : ∀ T : Over (Sp k), (T ⟶ A) → Prop | ∃ (B : Over (Sp k)) (_ : GrpObj B) (ψ : A ⟶ B),
      IsAbelianScheme B ∧ IsMonHom ψ ∧ P = fun T x => x ≫ π₀ = 1 ∧ x ≫ g = 1 ∧ x ≫ ψ = 1} := by sorry
