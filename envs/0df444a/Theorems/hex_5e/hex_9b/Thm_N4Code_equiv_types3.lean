-- Prove2me | Theorems.hex_5e.hex_9b.Thm_N4Code_equiv_types3
-- name    : N4Code.equiv_types3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:15:31.021418+00:00
-- url     : https://prove2.me/theorems/5e9b3acd-ba35-41ac-8651-185ed20d0f4e
-- title:
--   N4 Code: equiv types3
-- statement:
--   The N4 Code construction uses the equiv types3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1370-L1419
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L1370-L1419

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.equiv_types3 (C D : Code 3) (i j k : ℕ) (ρ : Equiv (Fin 4) (Fin 4)) (f : Fin 3 → Bool)
    (t1 t2 t3 : Fin 3)
    (_ht1 : colVal (C t1) = i) (_ht2 : colVal (C t2) = j) (_ht3 : colVal (C t3) = k)
    (huniq1 : ∀ u : Fin 3, colVal (C u) = i → u = t1)
    (huniq2 : ∀ u : Fin 3, colVal (C u) = j → u = t2)
    (huniq3 : ∀ u : Fin 3, colVal (C u) = k → u = t3)
    (htypes : ∀ t : Fin 3, colVal (C t) = i ∨ colVal (C t) = j ∨ colVal (C t) = k)
    (hne12 : t1 ≠ t2) (hne13 : t1 ≠ t3) (hne23 : t2 ≠ t3)
    (hD0 : D 0 = rowPermute ρ (if f t1 then flipCol (C t1) else C t1))
    (hD1 : D 1 = rowPermute ρ (if f t2 then flipCol (C t2) else C t2))
    (hD2 : D 2 = rowPermute ρ (if f t3 then flipCol (C t3) else C t3)) :
    Equivalent C D := by sorry
