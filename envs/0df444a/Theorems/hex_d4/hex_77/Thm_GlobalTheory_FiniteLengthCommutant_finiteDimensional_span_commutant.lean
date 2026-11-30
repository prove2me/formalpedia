-- Prove2me | Theorems.hex_d4.hex_77.Thm_GlobalTheory_FiniteLengthCommutant_finiteDimensional_span_commutant
-- name    : GlobalTheory.FiniteLengthCommutant.finiteDimensional_span_commutant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:55:37.507549+00:00
-- url     : https://prove2.me/theorems/d477914e-53a3-5fc8-aa49-726ee64716a6
-- title:
--   Finite Length Commutant: finite Dimensional span commutant
-- statement:
--   The Finite Length Commutant construction uses the finite Dimensional span commutant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanCommutant.lean#L208-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanCommutant.lean#L208-L218

import Mathlib
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteLengthCommutant

theorem GlobalTheory.FiniteLengthCommutant.finiteDimensional_span_commutant (V : Type) [AddCommGroup V] [Module ℂ V] (S : Set (Module.End ℂ V))
    (hr : Module.rank ℂ V ≤ Cardinal.aleph0)
    (hL : ∃ L : ℕ, ∀ (m : ℕ) (N : Fin m → Submodule ℂ V), StrictMono N → (∀ i, ∀ s ∈ S, ∀ x ∈ N i, s x ∈ N i) → m ≤ L)
    (v : V) :
    FiniteDimensional ℂ (Submodule.span ℂ {w : V | ∃ T : Module.End ℂ V, (∀ s ∈ S, s * T = T * s) ∧ T v = w}) := by sorry
