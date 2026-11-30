-- Prove2me | Theorems.hex_d6.hex_50.Thm_GlobalTheory_T_list_prod_update_conjugate
-- name    : GlobalTheory.T.list_prod_update_conjugate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:30:33.113635+00:00
-- url     : https://prove2.me/theorems/d6505fb3-be00-5766-923d-8eaf24b2a618
-- title:
--   T: list prod update conjugate
-- statement:
--   The T construction uses the list prod update conjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ListProdUpdateConjugateStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ListProdUpdateConjugateStatement.lean#L6-L10

import Mathlib
import Definitions.hex_1a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ListProdUpdateConjugate
import Mathlib
import Definitions.hex_fb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ListProdUpdateConjugateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.list_prod_update_conjugate : ∀ (M : Type) [Group M] (k : ℕ) (f : Fin k → M) (j : Fin k) (y : M),
    (List.ofFn (Function.update f j (f j * y))).prod =
      (List.ofFn f).prod * ((List.ofFn fun i => if j < i then f i else 1).prod⁻¹ * y *
        (List.ofFn fun i => if j < i then f i else 1).prod) := by sorry
