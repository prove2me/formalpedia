-- Prove2me | Theorems.hex_c3.hex_e8.Thm_CityAIROM_cr_unsalted_attack
-- name    : CityAIROM.cr_unsalted_attack
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:36.877383+00:00
-- url     : https://prove2.me/theorems/c3e8d5f4-cef2-5d0f-a637-a6ff141973bb
-- title:
--   Unsalted collision resistance falls to preprocessing
-- statement:
--   If $|Y|<|X|$ and $|X|^2\le 2^S$, there are an $S$-bit advice function $\mathrm{adv}:(X\to Y)\to[2^S]$ and a family of zero-query algorithms $A(s)$ such that for every $H:X\to Y$ the output $(x,x')=A(\mathrm{adv}(H))$ satisfies $x\ne x'$ and $H(x)=H(x')$.
-- source:
--   Y. Dodis, S. Guo, J. Katz, Fixing cracks in the concrete: random oracles with auxiliary input, revisited, EUROCRYPT 2017, https://doi.org/10.1007/978-3-319-56614-6_16 (motivation for salting: storing one collision); folklore attack.

import Mathlib
import Definitions.hex_c9.hex_5e.Def_CityAIROM

namespace CityAIROM

/-- **Unsalted collision resistance falls to preprocessing.** If `|Y| < |X|` and
`|X|² ≤ 2^S`, there is an `S`-bit advice function and a zero-query online algorithm that
outputs a collision of every oracle `H : X → Y`: the advice stores one colliding pair. -/
theorem cr_unsalted_attack {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {S : ℕ} (hXY : Fintype.card Y < Fintype.card X)
    (hS : Fintype.card X ^ 2 ≤ 2 ^ S) :
    ∃ (adv : (X → Y) → Fin (2 ^ S)) (A : Fin (2 ^ S) → OComp X Y (X × X)),
      (∀ s, (A s).QueryBounded 0) ∧
        ∀ H : X → Y, ((A (adv H)).eval H).1 ≠ ((A (adv H)).eval H).2 ∧
          H ((A (adv H)).eval H).1 = H ((A (adv H)).eval H).2 := by sorry

end CityAIROM
