-- Prove2me | Theorems.hex_5d.hex_58.Thm_AutobidInapprox_thm49_clause_accounting
-- name    : AutobidInapprox.thm49_clause_accounting
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:12:12.152672+00:00
-- url     : https://prove2.me/theorems/5d5828be-3171-5405-bad2-bec90d251f83
-- title:
--   Theorem 4.9 reduction: clause autobidder value (17) and payment bound (18)
-- statement:
--   These are displays (17) and (18) of the proof of Theorem 4.9, proved on the full welfare reduction instance.
--
--   Consider the welfare reduction instance of Theorem 4.9 with $\eta>0$, $K>0$, $\epsilon>0$, $M\ge1$ and a nonempty label set. Fix a second-price sequence $(\boldsymbol m^{(\tau)},\boldsymbol x^{(\tau)})_{\tau=1}^T$ satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1), and a clause $C$. For each round $\tau$, let
--
--   - $x_C^{(\tau)}$ be the fraction of the incumbent clause item won by the clause autobidder $C$;
--   - $p_C^{(\tau)}$ be the price $C$ faces on its clause item (the highest competing bid).
--
--   Then for every $t\le T$:
--
--   1. **(17)** the total value obtained by $C$ in the first $t$ rounds is
--   $$
--   \sum_{\tau=1}^t\sum_j x^{(\tau)}_{C,j}v_{C,j}=(1+\epsilon)\,t+\frac{1+\epsilon}{M}\sum_{\tau=1}^t x_C^{(\tau)};
--   $$
--   2. **(18)** the total payment of $C$ in the first $t$ rounds is at most
--   $$
--   \sum_{\tau=1}^t\sum_j x^{(\tau)}_{C,j}p^{(\tau)}_{C,j}\le\sum_{\tau=1}^t p_C^{(\tau)}+(1+\epsilon)\sum_{\tau=1}^t x_C^{(\tau)} .
--   $$
--
--   As the paper explains, (18) holds because the clause autobidder never bids more than $1+\epsilon$ on the incumbent clause item. So whenever it wins a positive fraction of that item, its price there is at most $1+\epsilon$. On the full instance one must also check two things: the clause autobidder wins its whole clause item in every round, and it never wins any other item (gadget items or other clauses' items). Both follow from Item 3 of Definition 4.1.
--
--   These two displays turn the clause autobidder's value-to-payment ratio $r_C^{(t)}$ into the inequality (20) that drives the welfare soundness argument.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9 (pp. 34-35, displays (17) and (18)), Table 5 (p. 16), Definition 4.1 (pp. 18-19)

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Value and payment of a clause autobidder, (17) and (18)** (arXiv:2602.09110v1, proof of
Theorem 4.9, pp. 34-35), on the full reduction instance `wcspInstance` (`η, K, ε > 0`, `M ≥ 1`,
nonempty label set). In every second-price sequence satisfying the `β`-approximate time-average
RoS constraints, for every clause `c` and every `t ≤ T`, writing `x_C^{(τ)}` for the fraction of the
incumbent clause item won by the clause autobidder `C = (c, 0)` and `p_C^{(τ)}` for the price of its
clause item in round `τ`:
* (17) the total value obtained by `C` after `t` rounds is `(1+ε) t + ((1+ε)/M) Σ_{τ ≤ t} x_C^{(τ)}`;
* (18) the total payment of `C` after `t` rounds is at most `Σ_{τ ≤ t} p_C^{(τ)} + (1+ε) Σ_{τ ≤ t} x_C^{(τ)}`. -/
theorem thm49_clause_accounting (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε β : ℝ) (hη : 0 < η) (hK : 0 < K) (hM : 1 ≤ M)
    (hε : 0 < ε) (T : ℕ) (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
    (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ)
    (hseq : (wcspInstance d L ι cl η M K ε).IsSecondPriceSeq T β m x) (c : ι) (t : ℕ)
    (ht : t ≤ T) :
    (wcspInstance d L ι cl η M K ε).cumValue x (Sum.inr (c, 0)) t =
        (1 + ε) * t + (1 + ε) / M * ∑ τ ∈ Finset.Icc 1 t, x τ (Sum.inr (c, 0)) (Sum.inr (c, 1)) ∧
      (wcspInstance d L ι cl η M K ε).cumPayment m x (Sum.inr (c, 0)) t ≤
        ∑ τ ∈ Finset.Icc 1 t,
            (wcspInstance d L ι cl η M K ε).highestOther (m τ) (Sum.inr (c, 0)) (Sum.inr (c, 0)) +
          (1 + ε) * ∑ τ ∈ Finset.Icc 1 t, x τ (Sum.inr (c, 0)) (Sum.inr (c, 1)) := by
  sorry

end AutobidInapprox
