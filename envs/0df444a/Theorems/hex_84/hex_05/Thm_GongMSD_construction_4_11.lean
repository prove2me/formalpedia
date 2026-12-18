-- Prove2me | Theorems.hex_84.hex_05.Thm_GongMSD_construction_4_11
-- name    : GongMSD.construction_4_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:04.755598+00:00
-- url     : https://prove2.me/theorems/8405e938-e010-5c3e-a983-cdd283e5229b
-- title:
--   Construction 4.11 — $64CCZ\to8CCZ$ at $d=4$: affine monomial codes on $\mathbb F_8^2$ and the three maximum logical sets
-- statement:
--   On all 64 points of $\mathbb F_8^2$ with X stabilizers $\mathrm{ev}(1),\mathrm{ev}(x),\mathrm{ev}(y),\mathrm{ev}(x^2),\mathrm{ev}(y^2)$: for each of the exponent sets (55), (56), (57), the rows $\mathrm{ev}(x^ay^b)$ followed by the stabilizers form an X-generator matrix satisfying Eq. (41) with $k=8$ and Z-distance $4$. Exactly 29 exponents $(a,b)\in[1,6]^2$ give a valid single logical row; any set of such exponents that jointly satisfies Eq. (41) with the stabilizers has at most 8 elements, and the sets of size 8 are exactly (55), (56), (57).
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - reading: "we find three maximum independent sets all of size 8" → the maximum is 8 and the maximum sets are exactly (55), (56), (57); reason: a depth-first search over the 29 candidates (evidence/chk_411.py) finds exactly these three; the Lean states the full claim
--   - encoding: the 64 points → columns labelled by $\mathbb F_8^2$; reason: order-free
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.11, p. 29

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

open Classical in
/-- **Construction 4.11** (`64CCZ → 8CCZ` at `d = 4`; arXiv:2608.09727v1, pp. 29-30). On all of
`F_8²`, with X stabilizers `1, x, y, x², y²`: for each exponent set (55), (56), (57) the 13 rows form
an X-generator matrix satisfying Eq. (41) with `k = 8` and Z-distance `4`; exactly 29 exponents
`(a, b) ∈ [1,6]²` give a valid single logical row; no 9 of them are jointly compatible; and the
compatible sets of size 8 are exactly (55), (56), (57). -/
theorem construction_4_11 :
    (∀ E ∈ ({exps55, exps56, exps57} : Set (Fin 8 → ℕ × ℕ)),
        IsXGenerator (mat411 (F := BinField 3) E) 8 ∧ Eq41 (mat411 (F := BinField 3) E) 8 ∧
          zDistance (mat411 (F := BinField 3) E) 8 = 4) ∧
      (Finset.univ.filter fun e : Fin 6 × Fin 6 =>
          Eq41 (mat411gen (F := BinField 3) (r := 1) fun _ => (e.1.val + 1, e.2.val + 1)) 1).card = 29 ∧
      ∀ (r : ℕ) (E : Fin r → ℕ × ℕ), Function.Injective E →
        (∀ t, 1 ≤ (E t).1 ∧ (E t).1 ≤ 6 ∧ 1 ≤ (E t).2 ∧ (E t).2 ≤ 6) →
        Eq41 (mat411gen (F := BinField 3) E) r →
          r ≤ 8 ∧ (r = 8 → Set.range E ∈ ({Set.range exps55, Set.range exps56, Set.range exps57} :
            Set (Set (ℕ × ℕ)))) := by sorry

end GongMSD
