-- Prove2me | Theorems.hex_66.hex_89.Thm_NSWUGHard_MS_mossel_lower
-- name    : NSWUGHard.MS.mossel_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:56:42.488165+00:00
-- url     : https://prove2.me/theorems/6689b57c-5659-5b64-9382-213271e87708
-- title:
--   Mossel's theorem for $\eta'_\varepsilon$ (lower bound)
-- statement:
--   Let $0<\varepsilon<1$. There are $d\ge1$ and $\tau>0$, depending only on $\varepsilon$, such that for every $R$ and every $f:\{0,1,2\}^R\to[0,1]$ with $\mathrm{Inf}_i^{\le d}(f)\le\tau$ for all $i$,
--   $$\mathbb E_{(x^1,\dots,x^4)\sim p_\varepsilon}\Big[\prod_{j=1}^4f(x^j)\Big]\ge(\mathbb E f)^4-\varepsilon.$$
--
--   This is the case of Theorem 2.6 used in the soundness parts of Theorems 3.4 and 4.1 (applied to $\eta'_\varepsilon$, which is balanced, pairwise independent and at least $\varepsilon/81$ everywhere).
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), Theorem 2.6, p. 9, as used in Theorem 3.4 (p. 12) and Theorem 4.1 (p. 18)

import Mathlib
import Definitions.hex_2b.hex_56.Def_NSWUGHard_PEps
import Definitions.hex_96.hex_94.Def_NSWUGHard_Influence

noncomputable section
open Classical

namespace NSWUGHard.MS

/-- Mossel's theorem (lower bound) for `η'_ε`: low degree-`d` influences force
`E_{p_ε}[Π_{j=1}^4 f(x^j)] ≥ (E f)^4 − ε` for `f : {0,1,2}^R → [0,1]`, with `d, τ` depending only on
`ε`. -/
theorem mossel_lower (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ d : ℕ, 0 < d ∧ ∃ τ : ℝ, 0 < τ ∧ ∀ (R : ℕ) (f : Cube 2 R → ℝ),
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ i : Fin R, degInfluence (q := 2) f d i ≤ τ) →
      cubeExp (q := 2) f ^ 4 - ε ≤ ∑ x : Fin 4 → Fin R → Fin 3, pEps R ε x * ∏ j : Fin 4, f (x j) := by
  sorry

end NSWUGHard.MS
