-- Prove2me | Theorems.hex_5b.hex_cc.Thm_GlobalTheory_T_integrable_ideles_power_decay
-- name    : GlobalTheory.T.integrable_ideles_power_decay
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:53:08.326313+00:00
-- url     : https://prove2.me/theorems/5bcc5b27-8ad9-57ef-95ad-664d7709119b
-- title:
--   T: integrable ideles power decay
-- statement:
--   The T construction uses the integrable ideles power decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableIdelesPowerDecayStatement.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableIdelesPowerDecayStatement.lean#L13-L16

import Mathlib
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_8f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecayStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integrable_ideles_power_decay : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ →
    ∀ (μ : Measure (idelesAt E (evI F))), μ.IsHaarMeasure → ∀ z : ℕ, 1 ≤ z →
    ∃ N : ℕ, Integrable (fun l : idelesAt E (evI F) => (GlobalTheory.Doubling.absE F E l.1 : ℝ) ^ z / (1 + ∑ w, ‖piInf (B.emb w) (l.1 : AE F E)‖) ^ N) μ := by sorry
