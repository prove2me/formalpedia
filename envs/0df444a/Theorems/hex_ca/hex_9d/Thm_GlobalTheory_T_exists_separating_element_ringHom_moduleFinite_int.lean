-- Prove2me | Theorems.hex_ca.hex_9d.Thm_GlobalTheory_T_exists_separating_element_ringHom_moduleFinite_int
-- name    : GlobalTheory.T.exists_separating_element_ringHom_moduleFinite_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:40:31.47883+00:00
-- url     : https://prove2.me/theorems/ca9d0b66-a794-4b03-a984-069279f4e144
-- title:
--   T: exists separating element ring Hom module Finite int
-- statement:
--   The T construction uses the exists separating element ring Hom module Finite int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparatingElementRingHomModuleFiniteIntStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparatingElementRingHomModuleFiniteIntStatement.lean#L5-L6

import Mathlib
import Definitions.hex_9e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparatingElementRingHomModuleFiniteInt
import Mathlib
import Definitions.hex_21.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparatingElementRingHomModuleFiniteIntStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_separating_element_ringHom_moduleFinite_int : ∀ (k : Type) [Field k] (C : Type) [CommRing C] [Module.Finite ℤ C] (S : Finset (C →+* k)) (χ₀ : C →+* k), ∃ c : C, ∀ χ ∈ S, χ ≠ χ₀ → χ c ≠ χ₀ c := by sorry
