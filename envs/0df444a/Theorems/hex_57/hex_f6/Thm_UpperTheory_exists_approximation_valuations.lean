-- Prove2me | Theorems.hex_57.hex_f6.Thm_UpperTheory_exists_approximation_valuations
-- name    : UpperTheory.exists_approximation_valuations
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:31:10.136083+00:00
-- url     : https://prove2.me/theorems/57f66340-ed18-4ca0-9a74-aa5d92f8e012
-- title:
--   Upper Theory: exists approximation valuations
-- statement:
--   The Upper Theory construction uses the exists approximation valuations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsApproximationValuations.lean#L41-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsApproximationValuations.lean#L41-L87

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_21.hex_2e.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsApproximationValuations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing NumberField IsDedekindDomain GlobalTheory.ValCount
open scoped Classical

theorem UpperTheory.exists_approximation_valuations :
    ∀ (F : Type) [Field F] [NumberField F] (O : ValuationSubring F), O ≠ ⊤ → ∀ s : Set (ValuationSubring F), s.Finite → (∀ V ∈ s, V ≠ ⊤) → ∃ x : F, x ≠ 0 ∧ x ∈ O.nonunits ∧ ∀ V ∈ s, V ≠ O → x ∈ V ∧ x⁻¹ ∈ V := by sorry
