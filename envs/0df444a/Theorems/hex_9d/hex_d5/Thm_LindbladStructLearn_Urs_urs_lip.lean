-- Prove2me | Theorems.hex_9d.hex_d5.Thm_LindbladStructLearn_Urs_urs_lip
-- name    : LindbladStructLearn.Urs.urs_lip
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:36:53.656532+00:00
-- url     : https://prove2.me/theorems/9dd50019-20d5-4898-8789-2ef43b346fee
-- title:
--   Sup and Lipschitz bounds for the rooted Ursell transform
-- statement:
--   The *rooted Ursell transform* of data $E$ indexed by subsets of a finite ordered set $S$ is defined recursively by
--   $$\mathrm{urs}(E)(S)=E(S)-\sum_{\substack{V\subsetneq S\\ \min S\in V}}\mathrm{urs}(E)(V)\,E(S\setminus V),\qquad \mathrm{urs}(E)(\emptyset)=0,$$
--   and $K_Q(y|_Y)=\mathrm{urs}\big(U\mapsto E_{Q|_U}(y|_Y)\big)(S_Q)$, where $S_Q$ is the support of the pair $Q$ and $Q|_U$ its restriction to $U$. The Möbius weight of a set function $f$ at $C$ is $W_C(f)=\sum_{Y\subseteq C}(-1)^{|C\setminus Y|}f(Y)$.
--
--   Let $|S|\le m$ and $M\ge1$. If $|E(U)|,|E'(U)|\le M$ and $|E(U)-E'(U)|\le\delta$ for all $U\subseteq S$, then
--   $$|\mathrm{urs}(E)(S)-\mathrm{urs}(E')(S)|\le L_m(M)\,\delta,$$
--   with explicit constants $S_0=L_0=0$, $S_{m+1}(M)=M+2^{m+1}S_m(M)M$, $L_{m+1}(M)=1+2^{m+1}\big(L_m(M)M+S_m(M)\big)$; moreover $|\mathrm{urs}(E)(S)|\le S_m(M)$. This controls how estimation errors of the coefficients propagate through the transform.
--
--   **Formalization Note** This lemma belongs to a corrected route to Theorem 1.1 (the paper's Lemma 4.1, Corollary 5.3 and Theorem 5.2 are false as stated, see the mission discussion). The vocabulary (`Lt`, `Lsum`, `Ef`, `urs`, `Kf`, `rpair`, `tsupp`, `Sep2`, `Rch`, `Anch`, the constants `uc`, `uD`, `uB`, `CG`, `uS`, `uL` and the error map `FK`) is defined in `Definitions.Def_LindbladStructLearn_Urs`; the Möbius weight `Wt` comes from `Definitions.Def_LindbladStructLearn_Learner18`.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Section 4 (Lemmas 4.1, 4.4, 4.7, eqs. (4.1)–(4.14)) and Section 5 (Theorem 5.2, Corollary 5.3, Algorithm 4); corrected via the rooted Ursell transform

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
theorem urs_lip {α : Type*} [LinearOrder α] (m : ℕ) (M : ℝ) (hM : 1 ≤ M) (E E' : Finset α → ℂ) (S : Finset α) (hS : S.card ≤ m)
    (hE : ∀ U ⊆ S, ‖E U‖ ≤ M) (hE' : ∀ U ⊆ S, ‖E' U‖ ≤ M) (δ : ℝ)
    (hδ : ∀ U ⊆ S, ‖E U - E' U‖ ≤ δ) :
    ‖urs E S - urs E' S‖ ≤ uL m M * δ := by sorry
end LindbladStructLearn.Urs
