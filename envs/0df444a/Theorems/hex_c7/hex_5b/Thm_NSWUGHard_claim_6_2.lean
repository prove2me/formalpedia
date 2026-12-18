-- Prove2me | Theorems.hex_c7.hex_5b.Thm_NSWUGHard_claim_6_2
-- name    : NSWUGHard.claim_6_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:22.520202+00:00
-- url     : https://prove2.me/theorems/c75bea44-3760-5f67-8cda-8bbb9779aa89
-- title:
--   Claim 6.2 — E_{b∈B}[E_x f_b(x)] = E_{a∈A}[E_x f_a(x)] on a bi-regular unique games instance
-- statement:
--   Let $(A\cup B,E,\Pi,[R])$ be a left- and right-regular unique games instance with at least one edge, and $f_a:\{0,1,2\}^R\to\mathbb R$ for $a\in A$. With $f_b(x)=\mathbb E_{a\in\mathrm{Nbd}(b)}[f_a(x\circ\pi_{a,b})]$ and $\mathbb E_x$, $\mathbb E_{b\in B}$, $\mathbb E_{a\in A}$ uniform averages, $\mathbb E_{b\in B}[\mathbb E_x f_b(x)]=\mathbb E_{a\in A}[\mathbb E_x f_a(x)]$.
--
--   Differences from the source:
--   - generalization: f_a the indicator that (a, x) receives a large good it values at c/(|A|3^R) in a feasible allocation of the GAP instance → arbitrary real functions f_a; reason: the proof (p. 22) uses only the permutation invariance of the uniform measure and regularity; the indicators are a special case
--   - generalization: the unique games instance of the NO case of Conjecture 2.1 (δ = ετ²/(8d)) → every left- and right-regular instance with E ≠ ∅; reason: the proof uses only regularity; a NO instance has E ≠ ∅ (otherwise 0 < δ·0 fails), and E ≠ ∅ makes all degrees positive so the averages are defined
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Claim 6.2, p. 21 (PDF 21)

import Mathlib
import Definitions.hex_30.hex_1a.Def_NSWUGHard_GoodNodes

noncomputable section
open Classical

namespace NSWUGHard

open UGInstance

/-- **Claim 6.2** (arXiv:2605.27098v2, proof of Theorem 1.3, p. 21):
`E_{b∈B}[E_x f_b(x)] = E_{a∈A}[E_x f_a(x)]`, where `f_b(x) = E_{a∈Nbd(b)} f_a(x∘π_{a,b})`, for a
left- and right-regular unique games instance with at least one edge and any functions
`f_a : {0,1,2}^R → ℝ`. -/
theorem claim_6_2 (L : UGInstance) (hreg : L.IsBiregular) (hE : L.E.Nonempty)
    (f : Fin L.nA → (Fin L.R → Fin 3) → ℝ) :
    (∑ b : Fin L.nB, cubeExp (q := 2) (L.fB f b)) / (L.nB : ℝ) =
      (∑ a : Fin L.nA, cubeExp (q := 2) (f a)) / (L.nA : ℝ) := by sorry

end NSWUGHard
