-- Prove2me | Theorems.hex_49.hex_18.Thm_GlobalTheory_ArchSchB_Iso_symp_change_zero_right
-- name    : GlobalTheory.ArchSchB.Iso.symp_change_zero_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:46:32.940485+00:00
-- url     : https://prove2.me/theorems/4918f15d-2fa4-517c-a681-f795d746093e
-- title:
--   Iso: symp change zero right
-- statement:
--   The Iso construction uses the symp change zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleAdaptedLagrangianEq.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleAdaptedLagrangianEq.lean#L41-L48

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtVecMulVecRight
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetAdditiveSubgroup
import Definitions.hex_f5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleAdaptedLagrangianEq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch GlobalTheory.ArchSchB
noncomputable section
open GlobalTheory GlobalTheory.ArchSchB GlobalTheory.ArchSchB.Iso

theorem GlobalTheory.ArchSchB.Iso.symp_change_zero_right {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A) (ξ : A)
    {α β α₁ β₁ α₂ β₂ : Type} [Fintype α] [Fintype β] [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    (JA : Matrix α α A) (JB : Matrix β β A) (P : Matrix α α₁ A) (Q : Matrix β β₁ A) (P' : Matrix α α₂ A)
    (Q' : Matrix β β₂ A) (u : Matrix α₁ β₁ A) (u' : Matrix α₂ β₂ A) (h : Qᵀ * JB * Q'.map c = 0) :
    symp (R := R) c ξ JA JB (P * u * Qᵀ) (P' * u' * Q'ᵀ) = 0 := by sorry
