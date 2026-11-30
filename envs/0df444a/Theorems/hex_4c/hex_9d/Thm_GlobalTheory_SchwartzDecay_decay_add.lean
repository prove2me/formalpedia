-- Prove2me | Theorems.hex_4c.hex_9d.Thm_GlobalTheory_SchwartzDecay_decay_add
-- name    : GlobalTheory.SchwartzDecay.decay_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:47:51.162229+00:00
-- url     : https://prove2.me/theorems/4c9d17fa-3a6e-5e26-a06c-26896cbc22ee
-- title:
--   Schwartz Decay: decay add
-- statement:
--   The Schwartz Decay construction uses the decay add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicRapidDecayOfMemAdelicSchwartzSpace.lean#L47-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicRapidDecayOfMemAdelicSchwartzSpace.lean#L47-L59

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_ae.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
open GlobalTheory GlobalTheory.SchwartzDecay
open NumberField.InfinitePlace.Completion
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

theorem GlobalTheory.SchwartzDecay.decay_add {Φ Ψ : (Fin N → AF F) → ℂ} (h : Decay Φ) (h' : Decay Ψ) : Decay (Φ + Ψ) := by sorry
