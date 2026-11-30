-- Prove2me | Theorems.hex_87.hex_1e.Thm_N4Code_class1_psi_nonneg
-- name    : N4Code.class1_psi_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:10:57.555861+00:00
-- url     : https://prove2.me/theorems/871e3314-62e5-4a5c-82a3-7d1dc49fd328
-- title:
--   N4 Code: class1 psi nonneg
-- statement:
--   For the Class-I `|1|=1`, `|3|=min>0` case, `Psi d ≥ 0` follows by chaining
--   `Σ α⁵ = W5Sum ≤ W3primeSum ≤ W3primeSumWide = W3Sum ≤ Σ α³`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2292-L2323
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2292-L2323

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_psi_nonneg {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ)
    (hd : 1 ≤ d)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h35 : count C 3 ≤ count C 5) (h36 : count C 3 ≤ count C 6)
    (htotal : totalCounts C {1, 3, 5, 6} = n) (hpos : 0 < count C 3) :
    Psi C t d ≥ 0 := by sorry
