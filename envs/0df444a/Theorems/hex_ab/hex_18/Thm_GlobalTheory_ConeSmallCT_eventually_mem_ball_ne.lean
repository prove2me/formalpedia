-- Prove2me | Theorems.hex_ab.hex_18.Thm_GlobalTheory_ConeSmallCT_eventually_mem_ball_ne
-- name    : GlobalTheory.ConeSmallCT.eventually_mem_ball_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:05:36.580606+00:00
-- url     : https://prove2.me/theorems/ab185b0e-6cee-5da6-a309-f17c4190e34a
-- title:
--   Cone Small CT: eventually mem ball ne
-- statement:
--   The Cone Small CT construction uses the eventually mem ball ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinMeromorphicContinuation.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinMeromorphicContinuation.lean#L21-L26

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
import Definitions.hex_40.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinMeromorphicContinuation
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
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallCT

theorem GlobalTheory.ConeSmallCT.eventually_mem_ball_ne {s₀ s : ℂ} {r : ℝ} (hs : s ∈ Metric.ball s₀ r) :
    ∀ᶠ z in 𝓝[≠] s, z ∈ Metric.ball s₀ r ∧ z ≠ s₀ := by sorry
