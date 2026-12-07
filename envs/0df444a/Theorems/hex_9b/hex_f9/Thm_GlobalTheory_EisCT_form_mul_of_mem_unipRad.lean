-- Prove2me | Theorems.hex_9b.hex_f9.Thm_GlobalTheory_EisCT_form_mul_of_mem_unipRad
-- name    : GlobalTheory.EisCT.form_mul_of_mem_unipRad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:03:22.850288+00:00
-- url     : https://prove2.me/theorems/9bf98dca-852c-5683-b154-8e69920c6ceb
-- title:
--   Eis CT: form mul of mem unip Rad
-- statement:
--   The Eis CT construction uses the form mul of mem unip Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentStabilizerDoubleCoset.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentStabilizerDoubleCoset.lean#L17-L31

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_e5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.EisCT

theorem GlobalTheory.EisCT.form_mul_of_mem_unipRad {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (C : Matrix (Fin n) (Fin r) E)
    {ν : GAd σ J} (hν : ν ∈ unipRad σ J C) :
    adMat F (cT (σ : E →+* E) C * J) * (matHom _ σ J ν).1 = adMat F (cT (σ : E →+* E) C * J) := by sorry
