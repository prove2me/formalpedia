-- Prove2me | Theorems.hex_51.hex_f8.Thm_GlobalTheory_T_trace_nondegenerate_partial_fourier_integral
-- name    : GlobalTheory.T.trace_nondegenerate_partial_fourier_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:39:15.811205+00:00
-- url     : https://prove2.me/theorems/51f8e0ce-2722-5417-99fe-5070b74137a1
-- title:
--   T: trace nondegenerate partial fourier integral
-- statement:
--   The T construction uses the trace nondegenerate partial fourier integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceNondegeneratePartialFourierIntegralStatement.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceNondegeneratePartialFourierIntegralStatement.lean#L17-L28

import Mathlib
import Definitions.hex_4b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceNondegeneratePartialFourierIntegral
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceNondegeneratePartialFourierIntegralStatement
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue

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
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.trace_nondegenerate_partial_fourier_integral : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ)
    (κ κa κb : Type) [Fintype κ] [Fintype κa] [Fintype κb] (ε : κ ≃ κa ⊕ (κb ⊕ κb)) (C : Matrix κa (Fin n) E),
    (∀ z : Fin n → E, (∀ k, ∑ j, Algebra.trace F E (C k j * z j) = 0) → z = 0) →
    ∀ μ₁ : @Measure (κb → AF F) (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ₁ →
    ∀ μ : @Measure (Fin n → AE F E) (borel _), GlobalTheory.SiegelAvg.IsHaarB μ →
      (∀ Ψ ∈ schA F κ, (letI : MeasurableSpace (Fin n → AE F E) := borel _;
        Integrable (fun y => GlobalTheory.DiagSiegel.diagInt μ₁ (fun v => Ψ (GlobalTheory.ThK.Adapt.glue ε
          (fun k => ∑ j, Algebra.trace (AF F) (AE F E) (inclR (F := F) (AF F) (C k j) * y j)) v))) μ)) ∧
      ∃ Λ ∈ (adeleClass F).adm κ, ∀ Ψ ∈ schA F κ, Λ Ψ = (letI : MeasurableSpace (Fin n → AE F E) := borel _;
        ∫ y, GlobalTheory.DiagSiegel.diagInt μ₁ (fun v => Ψ (GlobalTheory.ThK.Adapt.glue ε
          (fun k => ∑ j, Algebra.trace (AF F) (AE F E) (inclR (F := F) (AF F) (C k j) * y j)) v)) ∂μ) := by sorry
