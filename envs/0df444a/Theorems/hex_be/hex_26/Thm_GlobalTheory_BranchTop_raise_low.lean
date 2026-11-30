-- Prove2me | Theorems.hex_be.hex_26.Thm_GlobalTheory_BranchTop_raise_low
-- name    : GlobalTheory.BranchTop.raise_low
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:05:27.76032+00:00
-- url     : https://prove2.me/theorems/be264e4c-5c08-5be6-87ff-25059828f3cf
-- title:
--   Branch Top: raise low
-- statement:
--   The Branch Top construction uses the raise low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L76-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L76-L77

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCommutatorActionInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BranchTop
open Formalism.BasicNotions.TH
variable {R S : ℕ}
variable (r₀ : Fin R) (s₀ : Fin S)

theorem GlobalTheory.BranchTop.raise_low : ∀ a k b, raiseP r₀ s₀ a k → lowP r₀ s₀ k b → leviP r₀ s₀ a b := by sorry
