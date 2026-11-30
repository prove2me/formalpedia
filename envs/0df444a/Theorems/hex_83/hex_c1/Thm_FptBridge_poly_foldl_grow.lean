-- Prove2me | Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
-- name    : FptBridge.poly_foldl_grow
-- status  : Proved
-- author  : @shosonoda
-- created : 2026-11-27T13:57:10.771397+00:00
-- url     : https://prove2.me/theorems/83c11e42-0398-4414-8977-1b9f251daa92
-- title:
--   A left fold is polynomial-time if each step lengthens the accumulator's code by at most a multiple of the element's code plus a polynomial in the input length
-- statement:
--   **Setting.** `Automatic.Poly` is the polynomial-time calculus of the Boolean-stack runtime in `Definitions.Def_QuantumMaxCutFiniteNumericRuntime`: `Automatic.Poly g` says that some `PolyProgram` (a finite multi-stack machine with Boolean stacks, together with a polynomial) computes $g$ on the canonical codes `enc` of its arguments, halting on every argument within the polynomial evaluated at the length of the code of the argument.
--
--   **Statement.** Let `xs` (a list computed from the input $a$), `g0` (the initial accumulator, computed from $a$) and `op` (the step, as a function of the triple of the input, the accumulator and an element of the list) be `Automatic.Poly`. Suppose there are a number $c$ and a polynomial $D$ such that for every input $a$, accumulator $g$ and element $b$, $|\mathrm{enc}(\mathrm{op}\ a\ g\ b)|\le|\mathrm{enc}(g)|+c\,(2|\mathrm{enc}(b)|+1)+D(|\mathrm{enc}(a)|)$. Then $a\mapsto$ `(xs a).foldl (op a) (g0 a)` is `Automatic.Poly`. Here $2|\mathrm{enc}(b)|+1$ is the length that the element $b$ contributes to the code of a list containing it.
--
--   **Use.** Loops that copy or append the current element a bounded number of times: summing a list of numbers, filtering, concatenating, removing duplicates. With $c=0$ the hypothesis says that a step lengthens the code of the accumulator by at most $D(|\mathrm{enc}(a)|)$: counters, flags, a list that receives one entry of bounded size per step.
--
--   **Relation to the runtime.** This is the hypothesis of `PolyProgram.listFoldLinear` of the definition module, with an input $a$ that the step may read and the additional term $D$, in the `Automatic.Poly` form used with `fun_prop`.
-- source:
--   Infrastructure lemma, not taken from a paper. It is stated on the Boolean-stack runtime `Definitions.Def_QuantumMaxCutFiniteNumericRuntime` and was first used in the accepted proofs of `SingleExpBisect.Main.lemma_3_11`, `lemma_5_1`, `theorem_1_1` and `theorem_1_2` (S. Kumabe, arXiv:2611.05982, machine statements).

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

namespace FptBridge

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

/-- **Fold with growth bounded by the element.** A left fold with a polynomial-time step over
a polynomial-time list is polynomial-time if one step enlarges the code of the accumulator by at
most `c` times the length `2 * |b| + 1` that the element `b` contributes to the code of a list,
plus `D(|a|)` for a polynomial `D`. With `c = 0` this is a fold with additive growth. -/
theorem poly_foldl_grow {α β γ : Type} [Coding α] [Coding β] [Coding γ]
    {op : α → γ → β → γ} {xs : α → List β} {g0 : α → γ}
    (hop : Automatic.Poly (fun p : α × (γ × β) => op p.1 p.2.1 p.2.2))
    (hxs : Automatic.Poly xs) (hg : Automatic.Poly g0)
    (c : ℕ) (D : Polynomial ℕ)
    (hD : ∀ a g b, (enc (op a g b)).length ≤
      (enc g).length + c * (2 * (enc b).length + 1) + D.eval (enc a).length) :
    Automatic.Poly (fun a => (xs a).foldl (op a) (g0 a)) := by sorry

end FptBridge
