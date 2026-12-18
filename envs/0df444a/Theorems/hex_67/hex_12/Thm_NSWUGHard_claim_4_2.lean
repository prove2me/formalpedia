-- Prove2me | Theorems.hex_67.hex_12.Thm_NSWUGHard_claim_4_2
-- name    : NSWUGHard.claim_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:36.345978+00:00
-- url     : https://prove2.me/theorems/67120b53-a19e-5ce6-845d-4c418c7fe1fa
-- title:
--   Claim 4.2 — |B'| ≤ ε|B| in the NO case of the Theorem 4.1 reduction
-- statement:
--   Let $(A\cup B,E,\Pi,[R])$ be a left- and right-regular unique games instance with $R\ge1$ in the NO case for $\delta=\varepsilon\tau^2/(8d)$ (no labeling satisfies a $\delta$ fraction of the edges), where $\varepsilon\in(0,1)$, $d\ge1$ is an integer and $\tau>0$. Let $X$ be an allocation of the reduction instance of Theorem 4.1 (large goods valued $1/\varepsilon$, $\lfloor\delta|A|\rfloor3^{R-1}$ dummy goods) in which $2n/3$ of the $n=|A|3^R$ agents receive a large good they value at $1/\varepsilon$. Let $f_a(x)=1$ if $(a,x)$ receives a large good, $f_b(x)=\mathbb E_{a\in\mathrm{Nbd}(b)}[f_a(x\circ\pi_{a,b})]$, and $B'=\{b\in B:\exists i,\ \mathrm{Inf}^{\le d}_i(f_b)>\tau\}$. Then $|B'|\le\varepsilon|B|$.
--
--   Differences from the source:
--   - generalization: d and τ given by Theorem 2.6 for η'_ε and ε → every integer d ≥ 1 and real τ > 0; reason: the proof uses only Lemma 2.4 and the NO case for δ = ετ²/(8d); the paper's d, τ are particular values
--   - generalization: ε a rational constant in (0, 1) (Section 4) → every real ε ∈ (0, 1); reason: rationality is only needed to build a rational instance, not in the claim
--   - reading: f_a(x) = 1 if (a, x) is allocated a large good → f_a(x) = 1 if (a, x) is allocated one of the large goods of a (those it values at 1/ε); reason: these are the large goods (a, x) values; when 2n/3 agents receive a valued large good every large good is allocated to its own group, so the readings coincide
--   - encoding: δ_B, the common right degree, in the value q → |Nbd(b)| of the good's node b; reason: equal under right regularity
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Claim 4.2, p. 17 (PDF 17)

import Mathlib
import Definitions.hex_ae.hex_83.Def_NSWUGHard_Reduction
import Definitions.hex_30.hex_1a.Def_NSWUGHard_GoodNodes

noncomputable section
open Classical

namespace NSWUGHard

open UGInstance

/-- **Claim 4.2** (arXiv:2605.27098v2, proof of Theorem 4.1, NO case, p. 17): `|B'| ≤ ε|B|`.
Context: `L` has a positive label count and is a left- and right-regular unique games instance in
the NO case of Conjecture 2.1
for `δ = ετ²/(8d)` (no labeling satisfies a `δ` fraction of its edges); `X` is an allocation of
the reduction instance (large goods valued `1/ε`, `⌊δ|A|⌋3^{R−1}` dummy goods) in which `2n/3`
of the `n = |A|·3^R` agents receive a large good they value at `1/ε`; `f_a(x) = 1` iff `(a, x)`
receives a large good; `f_b(x) = E_{a∈Nbd(b)} f_a(x∘π_{a,b})`; and `B'` is the set of `b ∈ B`
with `Inf_i^{≤d}(f_b) > τ` for some `i`. Here `d ≥ 1` and `τ > 0` are arbitrary (the paper takes
the `d, τ` of Theorem 2.6 for `η'_ε` and `ε`). -/
theorem claim_4_2 (L : UGInstance) (hR : 0 < L.R) (hreg : L.IsBiregular) (ε τ : ℝ) (d : ℕ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hτ : 0 < τ) (hd : 1 ≤ d)
    (hNo : L.No (ε * τ ^ 2 / (8 * d)))
    (X : Allocation L.RAgent (L.RGood (ε * τ ^ 2 / (8 * d))))
    (hX : 3 * (Finset.univ.filter (fun u : L.RAgent => L.OwnLargeRecipient X u)).card =
      2 * (L.nA * 3 ^ L.R)) :
    ((L.goodNodes (L.fA X) d τ).card : ℝ) ≤ ε * (L.nB : ℝ) := by sorry

end NSWUGHard
