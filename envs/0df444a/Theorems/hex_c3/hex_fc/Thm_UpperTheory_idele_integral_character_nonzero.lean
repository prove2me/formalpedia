-- Prove2me | Theorems.hex_c3.hex_fc.Thm_UpperTheory_idele_integral_character_nonzero
-- name    : UpperTheory.idele_integral_character_nonzero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:55:02.538764+00:00
-- url     : https://prove2.me/theorems/c3fc5d88-dedb-5f41-bea1-2a093882c28e
-- title:
--   Upper Theory: idele integral character nonzero
-- statement:
--   The Upper Theory construction uses the idele integral character nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/IdeleIntegralCharacterNonzero.lean#L61-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/IdeleIntegralCharacterNonzero.lean#L61-L86

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
import Definitions.hex_a5.hex_d3.Def_Development_AutomorphicArithmetic_DivisorFrames_IdeleIntegralCharacterNonzero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open scoped Classical
open GlobalTheory.ArchIdeleDecay MeasureTheory.Measure
attribute [local instance] secondCountable_unitsC borel_unitsC

theorem UpperTheory.idele_integral_character_nonzero :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), IsCMExt F E σ → ∀ (μ : Measure (idelesAt E (evI F))), μ.IsHaarMeasure →
        ∀ (ν : Chr F E) (κ : InfinitePlace F → ℤ), HasExp B.emb ν κ → ∀ e : ℕ,
        ∃ c : ℂ, c ≠ 0 ∧ ∀ Φ : (InfinitePlace F → ℂ) → ℂ, Continuous Φ →
          ∫ l : idelesAt E (evI F), ((ν l.1 : ℂ) * ((GlobalTheory.Doubling.absE F E l.1 : ℝ) : ℂ) ^ (e + 1)) * Φ (fun w => piInf (B.emb w) (l.1 : AE F E)) ∂μ =
            c * ∫ s, Φ s * FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.wt κ e s := by sorry
