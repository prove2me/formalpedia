-- Prove2me | Theorems.hex_94.hex_75.Thm_LindbladStructLearn_Urs_anch_marked_le
-- name    : LindbladStructLearn.Urs.anch_marked_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:34:54.935632+00:00
-- url     : https://prove2.me/theorems/9475b8ee-d2d1-4b5c-a6f0-b80e53fd35f6
-- title:
--   Weighted count of anchored connected sets with one marked element
-- statement:
--   Let $\iota$ be a finite set and $s:\iota\to 2^{[n]}$ assign to each element a set of at most $k\ge1$ qubits. A finite set $C\subseteq\iota$ is *anchored at qubit $i$* if every element of $C$ can be reached from an element whose set contains $i$ by a chain of elements of $C$ with pairwise overlapping sets. Let $w,v\ge0$ be weights with
--   $$\sum_{b:\,j\in s(b)}w_b\le G,\qquad \sum_{b:\,j\in s(b)}v_b\le D\qquad\text{for every qubit } j,$$
--   and assume $4ekG\le1$. Then for every qubit $i$
--   $$\sum_{\substack{C\ \text{anchored at } i\\ |C|\ge2}}\ \sum_{b\in C}v_b\prod_{c\in C\setminus\{b\}}w_c\;\le\;8e^3k^2\,G\,D.$$
--
--   This is a Kotecký–Preiss type count (the paper's Lemma 4.4) with one distinguished element, used to bound the higher-order cluster contributions to the Jacobian error.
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
open Classical
theorem anch_marked_le {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n)) (w v : ι → ℝ) (hw : ∀ b, 0 ≤ w b) (hv : ∀ b, 0 ≤ v b) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : ∀ b, (s b).card ≤ k) (G D : ℝ) (hG0 : 0 ≤ G) (hD0 : 0 ≤ D)
    (hG : ∀ j : Fin n, ∑ b ∈ Finset.univ.filter (fun b => j ∈ s b), w b ≤ G)
    (hD : ∀ j : Fin n, ∑ b ∈ Finset.univ.filter (fun b => j ∈ s b), v b ≤ D)
    (hsmall : 4 * Real.exp 1 * k * G ≤ 1) (i : Fin n) :
    ∑ C ∈ (Finset.univ : Finset (Finset ι)).filter (fun C => Anch s {i} C ∧ 2 ≤ C.card),
      ∑ b ∈ C, v b * ∏ c ∈ C.erase b, w c ≤ 8 * Real.exp 3 * k ^ 2 * G * D := by sorry
end LindbladStructLearn.Urs
