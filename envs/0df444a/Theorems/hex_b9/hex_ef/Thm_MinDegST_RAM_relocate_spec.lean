-- Prove2me | Theorems.hex_b9.hex_ef.Thm_MinDegST_RAM_relocate_spec
-- name    : MinDegST.RAM.relocate_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T11:02:29.969498+00:00
-- url     : https://prove2.me/theorems/b9efa326-cc00-5469-ae85-1417a7ca27bc
-- title:
--   Specification of the input relocation program
-- statement:
--   Let the registers be bounded by `V` in absolute value, with register $0$ equal to $L \ge 1$ and register $2$ equal to $x \ge 0$, and let $32(x+2L) + L + 70 \le V$. Then `relocate` terminates within $6L+300$ steps with values bounded by `V`. Writing $B = 32(x+2L)+32$, afterwards register $0$ is $L$, register $1$ is $B$, register $B+p$ holds the original register $p$ for every $p \le L$ and every $p < 32$, every register at an address at least $B+L+32$ that was zero is still zero, and all registers remain bounded by `V`. The statement is in continuation form: it gives `Runs V relocate σ Q` for every `Q` that follows from these properties.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 17.5

import Mathlib.Logic.Function.Basic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt

namespace MinDegST.RAM

theorem relocate_spec {V : ℕ} (σ : Regs) (L x : ℕ) (hL : 1 ≤ L) (h0 : σ 0 = L) (h2 : σ 2 = x)
    (hb : Bounded V σ) (hV : 32 * (x + 2 * L) + L + 70 ≤ V) (Q : ℕ → Regs → Prop)
    (hQ : ∀ k, ∀ σ' : Regs, ∀ B : ℕ, k ≤ 6 * L + 300 → B = 32 * (x + 2 * L) + 32 →
      σ' 0 = L → σ' 1 = B → (∀ p, p ≤ L ∨ p < 32 → σ' (B + p) = σ p) →
      (∀ a, B + L + 32 ≤ a → σ a = 0 → σ' a = 0) → Bounded V σ' → Q k σ') :
    Runs V relocate σ Q := by sorry

end MinDegST.RAM
