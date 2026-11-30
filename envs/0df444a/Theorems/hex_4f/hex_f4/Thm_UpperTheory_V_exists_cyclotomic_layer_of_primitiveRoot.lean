-- Prove2me | Theorems.hex_4f.hex_f4.Thm_UpperTheory_V_exists_cyclotomic_layer_of_primitiveRoot
-- name    : UpperTheory.V.exists_cyclotomic_layer_of_primitiveRoot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:31:20.452918+00:00
-- url     : https://prove2.me/theorems/4ff4809e-982a-4b8a-85c5-4a7ad58618fd
-- title:
--   V: exists cyclotomic layer of primitive Root
-- statement:
--   The V construction uses the exists cyclotomic layer of primitive Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/layerex.lean#L66-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/layerex.lean#L66-L93

import Mathlib
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_3b.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_layerex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HC UpperTheory.Top UpperTheory.V
open Polynomial

theorem UpperTheory.V.exists_cyclotomic_layer_of_primitiveRoot :
    ∀ (l j : ℕ), l.Prime → l ≠ 2 → ∀ (L : Type) [Field L] [NumberField L], (∃ z : L, IsPrimitiveRoot z l) →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L'), IsLayer l j L L' := by sorry
