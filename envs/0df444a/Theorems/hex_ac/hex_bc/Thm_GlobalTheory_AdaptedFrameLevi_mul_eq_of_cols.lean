-- Prove2me | Theorems.hex_ac.hex_bc.Thm_GlobalTheory_AdaptedFrameLevi_mul_eq_of_cols
-- name    : GlobalTheory.AdaptedFrameLevi.mul_eq_of_cols
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:27:03.546003+00:00
-- url     : https://prove2.me/theorems/acbcb899-f3cd-5fd9-afdf-364081153811
-- title:
--   Adapted Frame Levi: mul eq of cols
-- statement:
--   The Adapted Frame Levi construction uses the mul eq of cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedRealLineThird.lean#L24-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedRealLineThird.lean#L24-L45

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_62.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteCompactLeviLift
import Definitions.hex_78.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOneParameterLinesOfLieLines
import Definitions.hex_2d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleWithArchimedeanComponents
import Definitions.hex_e7.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealLineThird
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.AdaptedFrameLevi
open Matrix

theorem GlobalTheory.AdaptedFrameLevi.mul_eq_of_cols {R ι : Type} [CommRing R] [Fintype ι] {d d₁ : ℕ} (K : Matrix (Fin d) (Fin d) R)
    (C : Matrix (Fin d) ι R) (C' : Matrix ι (Fin d) R) (hC : C * C' = 1) (I : Matrix (Fin d) (Fin d₁) R)
    (P : Matrix (Fin d₁) (Fin d) R) (hP : P * I = 1) (S : ι → Prop)
    (hS : ∀ a, S a → (P *ᵥ fun j => C j a) = 0)
    (hT : ∀ a, ¬ S a → (∃ z, (fun j => C j a) = I *ᵥ z) ∧ (K *ᵥ fun j => C j a) = fun j => C j a) : K * I = I := by sorry
