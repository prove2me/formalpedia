-- Prove2me | Theorems.hex_ce.hex_a1.Thm_AutobidInapprox_conservative_ext_approx
-- name    : AutobidInapprox.conservative_ext_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:59:35.896663+00:00
-- url     : https://prove2.me/theorems/cea108f4-f871-5a7f-8578-b0bc2f1e1e29
-- title:
--   Lemma 3.7 for $\beta$-approximate equilibria: conservative extensions restrict
-- statement:
--   This is Lemma 3.7 (conservative extension of autobidding instances) for $\beta$-approximate autobidding equilibria (Definition 2.5). Remark 2.7 states that the Section 3 reduction carries over to approximate equilibria; this lemma is the gluing step of that reduction.
--
--   Let $I=(N,S,\cdot)$ and $I'=(N',S',\cdot)$ be autobidding instances without reserve prices, with $N\subseteq N'$ and $S\subseteq S'$. Assume:
--
--   1. original autobidders value original items in $I'$ exactly as in $I$, and $I'$ has the same multiplier bound $M$;
--   2. for every original autobidder $i\in N$ and original item $j\in S$, the highest competing bid $\max_{i'\ne i}m_{i'}v_{i'j}$ in $I'$ equals the one in $I$, i.e. new autobidders never set an original price.
--
--   Let $(\boldsymbol m,\boldsymbol x)$ be a $\beta$-approximate autobidding equilibrium of $I'$ in which no original autobidder obtains a positive fraction of a new item ($x_{ij}=0$ for $i\in N$, $j\in S'\setminus S$), and no new autobidder obtains a positive fraction of an original item ($x_{ij}=0$ for $i\in N'\setminus N$, $j\in S$). Then the restriction
--   $$\big((m_i)_{i\in N},\ (x_{ij})_{i\in N,\,j\in S}\big)$$
--   is a $\beta$-approximate autobidding equilibrium of $I$.
--
--   Consequently, any property established for the approximate equilibria of a gadget persists when the gadget is embedded in a larger instance, just as for exact equilibria.
--
--   **Formalization Note** The inclusions are embeddings `eN : N ↪ N'` and `eS : S ↪ S'`. The paper's preconditions ("never obtains a positive fraction, no matter the multipliers") are imposed on the given equilibrium allocation. Condition 2 makes explicit the requirement, also needed in the exact version, that new autobidders do not change the second price of an original item.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.7 (p. 13, proof p. 27), Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Conservative extension for approximate equilibria** (arXiv:2602.09110v1, Lemma 3.7 and
Remark 2.7). Let `I = (N, S, ·)` and `I' = (N', S', ·)` with `N ⊂ N'`, `S ⊂ S'` (embeddings `eN`,
`eS`), where `I'` agrees with `I` on values of original autobidders for original items, has the same
multiplier bound, and new autobidders do not change the highest competing bid of an original
autobidder on an original item. If `(m, x)` is a `β`-approximate autobidding equilibrium of `I'`
(Definition 2.5) in which original autobidders obtain no fraction of new items and new autobidders
obtain no fraction of original items, then its restriction to `N × S` is a `β`-approximate
autobidding equilibrium of `I`. -/
theorem conservative_ext_approx {N S N' S' : Type} [Fintype N] [Fintype S] [Fintype N']
    [Fintype S'] (I : Instance N S) (I' : Instance N' S') (eN : N ↪ N') (eS : S ↪ S') (β : ℝ)
    (m : N' → ℝ) (x : N' → S' → ℝ)
    (hval : ∀ i j, I'.val (eN i) (eS j) = I.val i j) (hM : I'.M = I.M)
    (hho : ∀ i j, I'.highestOther m (eN i) (eS j) = I.highestOther (fun i' => m (eN i')) i j)
    (hold : ∀ i j', j' ∉ Set.range eS → x (eN i) j' = 0)
    (hnew : ∀ i' j, i' ∉ Set.range eN → x i' (eS j) = 0)
    (h : I'.IsApproxEquilibrium β m x) :
    I.IsApproxEquilibrium β (fun i => m (eN i)) (fun i j => x (eN i) (eS j)) := by
  sorry

end AutobidInapprox
