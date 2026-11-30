-- Prove2me | Theorems.hex_d8.hex_20.Thm_GlobalTheory_SWQ_decay_ops
-- name    : GlobalTheory.SWQ.decay_ops
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:44:54.583448+00:00
-- url     : https://prove2.me/theorems/d8205d80-085b-597c-aaa3-62adece16c62
-- title:
--   SWQ: decay ops
-- statement:
--   The SWQ construction uses the decay ops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousBdGen.lean#L165-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousBdGen.lean#L165-L219

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_8b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousBdGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SWQ

theorem GlobalTheory.SWQ.decay_ops : ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (ψ : AddChar (AF F) ℂ)
    (lam : InfinitePlace F → ℝ) (ν : Measure (AF F)) (a : Fin N → F), Ctx ψ lam ν a →
    ∀ Φ : (Fin N → AF F) → ℂ, Decay Φ → (∀ b, Decay (Ub ψ a b Φ)) ∧ (∀ x y, Decay (rho ψ a x y Φ)) ∧
      (∀ t : AF F, IsUnit t → Decay (Da t Φ)) ∧ (∀ c : ℂ, Decay (c • Φ)) ∧
      ∀ g : GL (Fin N) (AF F), Decay fun u => Φ ((g : Matrix (Fin N) (Fin N) (AF F)).mulVec u) := by sorry
