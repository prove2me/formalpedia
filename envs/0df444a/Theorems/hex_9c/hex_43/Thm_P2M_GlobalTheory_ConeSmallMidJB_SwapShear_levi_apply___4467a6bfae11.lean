-- Prove2me | Theorems.hex_9c.hex_43.Thm_P2M_GlobalTheory_ConeSmallMidJB_SwapShear_levi_apply___4467a6bfae11
-- name    : P2M_GlobalTheory_ConeSmallMidJB_SwapShear_levi_apply___4467a6bfae11
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:33:44.303094+00:00
-- url     : https://prove2.me/theorems/9c434e9a-7319-59b2-9fbb-0ca723025321
-- title:
--   P2 M Global Theory Cone Small Mid JB Swap Shear levi apply   4467a6bfae11: P2 M Global Theory Cone Small Mid JB Swap Shear levi apply   4467a6bfae11
-- statement:
--   The P2 M Global Theory Cone Small Mid JB Swap Shear levi apply   4467a6bfae11 construction uses the P2 M Global Theory Cone Small Mid JB Swap Shear levi apply   4467a6bfae11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBReducedTripleSecond.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBReducedTripleSecond.lean#L117-L120

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCm
import Definitions.hex_8e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBReducedTripleSecond
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallMidJB
open GlobalTheory.ConeSmallMidJB.SwapShear
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_ConeSmallMidJB_SwapShear_levi_apply___4467a6bfae11 {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁} {t : (AE F E)ˣ}
    {h₁ : UA σ W₁.J} {h : UA σ W.J} (hl : IsLevi H' t h₁ h) (s : Fin d₁ → AE F E) :
    mat h *ᵥ (incM F H'.ι *ᵥ s) = incM F H'.ι *ᵥ (mat h₁ *ᵥ s) := by sorry

alias «GlobalTheory».«ConeSmallMidJB».«SwapShear».«levi_apply_ι» := P2M_GlobalTheory_ConeSmallMidJB_SwapShear_levi_apply___4467a6bfae11
