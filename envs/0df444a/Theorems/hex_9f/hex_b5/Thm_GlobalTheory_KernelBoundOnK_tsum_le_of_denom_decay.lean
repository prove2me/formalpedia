-- Prove2me | Theorems.hex_9f.hex_b5.Thm_GlobalTheory_KernelBoundOnK_tsum_le_of_denom_decay
-- name    : GlobalTheory.KernelBoundOnK.tsum_le_of_denom_decay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:38:19.759367+00:00
-- url     : https://prove2.me/theorems/9fb50aa5-1067-5b26-9d3e-474acc3cad4a
-- title:
--   Kernel Bound On K: tsum le of denom decay
-- statement:
--   The Kernel Bound On K construction uses the tsum le of denom decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentTwelfth.lean#L18-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentTwelfth.lean#L18-L82

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMixedEmbeddingNatMulLe
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSummableMajorantAdelicSchwartzLocallyUnifo
import Definitions.hex_16.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneThetaLiftStatement
import Definitions.hex_49.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneFourierStatement
import Definitions.hex_98.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentTwelfth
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
open GlobalTheory GlobalTheory.KernelBoundOnK
open scoped Classical

theorem GlobalTheory.KernelBoundOnK.tsum_le_of_denom_decay (E : Type) [Field E] [NumberField E] (d : ℕ) :
    ∃ (K : ℕ) (C₀ : ℝ), 0 ≤ C₀ ∧ ∀ (N : ℕ) (f : (Fin d → E) → ℝ), 1 ≤ N → (∀ w, 0 ≤ f w) →
      (∀ w, f w ≠ 0 → ∀ i, ∃ o : 𝓞 E, (N : E) * w i = o) →
      ∀ A : ℝ, (∀ w, f w * (1 + ∑ i, ∑ v : InfinitePlace E, v (w i)) ^ K ≤ A) →
        Summable f ∧ ∑' w, f w ≤ C₀ * (N : ℝ) ^ K * A := by sorry
