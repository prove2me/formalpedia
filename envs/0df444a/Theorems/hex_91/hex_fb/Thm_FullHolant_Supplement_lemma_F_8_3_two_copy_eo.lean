-- Prove2me | Theorems.hex_91.hex_fb.Thm_FullHolant_Supplement_lemma_F_8_3_two_copy_eo
-- name    : FullHolant.Supplement.lemma_F_8_3_two_copy_eo
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:43:01.47105+00:00
-- url     : https://prove2.me/theorems/91fb0222-e57f-509b-9d11-729eb95dc1ea
-- title:
--   Definition F.8.3 — two central copies leave two external ones, mixed choices are impossible, and there are $15^2\cdot 4! = 5400$ labelled two-copy contractions
-- statement:
--   Let $U = [6]$ be the variables of an arity-six mountain $M = a\delta_{0^6} + b\delta_{1^6} + Q$ whose central part $Q$ is supported on weight-three strings. A two-copy contraction leaves a two-set $A$ external on the first copy and a two-set $B$ external on the second. It joins every $r \in I_A = U \setminus A$ to $\pi(r) \in I_B = U \setminus B$ by an $X$-edge, for a bijection $\pi : I_A \to I_B$.
--
--   1. **Two central assignments are EO.** Let $x, y \in \{0,1\}^6$ both have weight $3$ and satisfy the $X$-edge constraints $y_{\pi(r)} = 1 - x_r$ for all $r \in I_A$. Then the external strings carry exactly two ones:
--   $$\mathrm{wt}(x|_A) + \mathrm{wt}(y|_B) = 2.$$
--   2. **Mixed choices are impossible.** If $\mathrm{wt}(x) = 3$, then no four variables of $x$ are equal. A copy using an endpoint forces four variables of the central copy to be equal through the four $X$-edges, so it cannot be combined with a central copy.
--   3. **Counting.** There are $\binom{6}{2} = 15$ choices for each of $A$ and $B$ and $4! = 24$ bijections $\pi$, so
--   $$15^2 \cdot 4! = 5400$$
--   labelled two-copy contractions $C_{A,B,\pi}$.
--
--   Items 1 and 2, together with the endpoint case, show that every two-copy contraction $C_{A,B,\pi}$ of Definition F.8.3 is an EO quaternary signature and that formula (F.34) lists all of its contributions. Item 3 is the count of signatures in the hypothesis of Lemma F.8.4.
--
--   **Formalization Note.** Strings are `Fin 6 → Bool`, and $\pi$ is a permutation of `Fin 6` mapping $U \setminus A$ into $U \setminus B$; only its values on $I_A$ matter. Weights are cardinalities of filters.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Definition F.8.3 and the discussion after Eq. (F.34) ('A mixed choice would force four variables of the central copy to be equal, which is incompatible with its weight-three support. The endpoint choices leave two external ones, as do two central assignments after the four internal X-edges each account for one bit equal to one. Thus the output is EO. There are 15^2 · 4! = 5400 labelled two-copy contractions'), pp.F-57–F-58 (PDF pp.75–76).

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fintype

namespace FullHolant.Supplement

theorem lemma_F_8_3_two_copy_eo :
    (∀ (x y : Fin 6 → Bool) (A B : Finset (Fin 6)) (π : Fin 6 ≃ Fin 6),
      A.card = 2 → B.card = 2 → (∀ r, r ∉ A → π r ∉ B) →
      (Finset.univ.filter (fun i => x i = true)).card = 3 →
      (Finset.univ.filter (fun i => y i = true)).card = 3 →
      (∀ r, r ∉ A → y (π r) = !x r) →
      (A.filter (fun i => x i = true)).card + (B.filter (fun i => y i = true)).card = 2) ∧
    ((Finset.univ : Finset (Fin 6)).powersetCard 2).card = 15 ∧
    Fintype.card (Fin 4 ≃ Fin 4) = 24 ∧ 15 ^ 2 * Nat.factorial 4 = 5400 ∧
    (∀ (x : Fin 6 → Bool), (Finset.univ.filter (fun i => x i = true)).card = 3 →
      ∀ S : Finset (Fin 6), S.card = 4 → ¬ ∀ i ∈ S, ∀ j ∈ S, x i = x j) := by sorry

end FullHolant.Supplement
