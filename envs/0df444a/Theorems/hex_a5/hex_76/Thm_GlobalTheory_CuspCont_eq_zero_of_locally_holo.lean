-- Prove2me | Theorems.hex_a5.hex_76.Thm_GlobalTheory_CuspCont_eq_zero_of_locally_holo
-- name    : GlobalTheory.CuspCont.eq_zero_of_locally_holo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:27:17.740333+00:00
-- url     : https://prove2.me/theorems/a5761cda-9cd6-506a-b0cf-b3828e711ded
-- title:
--   Cusp Cont: eq zero of locally holo
-- statement:
--   The Cusp Cont construction uses the eq zero of locally holo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinUnfoldingRapidDecay.lean#L18-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinUnfoldingRapidDecay.lean#L18-L58

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_f9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinUnfoldingRapidDecay
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
noncomputable section
open GlobalTheory GlobalTheory.CuspCont
open Metric

theorem GlobalTheory.CuspCont.eq_zero_of_locally_holo (g : ℂ → ℂ) (s₀ : ℂ) (R₀ : ℝ)
    (hloc : ∀ s₁ : ℂ, ∃ (k : ℕ) (r : ℝ) (G : ℂ → ℂ), 0 < r ∧ (s₁ = s₀ → k = 0) ∧
      DifferentiableOn ℂ G (ball s₁ r) ∧ ∀ s ∈ ball s₁ r, (s ≠ s₁ ∨ k = 0) → G s = (s - s₁) ^ k * g s)
    (hvan : ∀ s : ℂ, R₀ < s.re → g s = 0) : g s₀ = 0 := by sorry
