-- Prove2me | Theorems.hex_c4.hex_61.Thm_AgnosticTNS_Aux_C57_contraction_resource_bounds
-- name    : AgnosticTNS.Aux.C57.contraction_resource_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:00:49.949501+00:00
-- url     : https://prove2.me/theorems/c46138ac-c825-5092-b13d-aaa04a64ea96
-- title:
--   Resource bounds from a contraction sequence: $r_i d^{a_i}\le d^2\chi^{3C}$
-- statement:
--   This is the resource estimate in the proof of Corollary 5.7 (direct tomography from a contraction sequence).
--
--   Let $G=([n],E)$ be a connected simple graph with $n\ge2$, let $d\ge2$ and $\chi\ge1$, and let a contraction sequence of $G$ of complexity $C$ be given. Then there is a learning sequence $(S_i,I_i,F_i)_{i=1}^{L}$ for $G$ of length $L=n-1$ such that, with $r_i=\chi^{|\mathrm{cut}_G(S_i)|}$, $q_j=\lceil\log_d r_j\rceil$ and $a_i=|F_i|+\sum_{j\in I_i}q_j$, every step $i$ satisfies
--   $$
--   r_i\le\chi^{C},\qquad d^{a_i}\le d^2\chi^{2C},\qquad r_i\,d^{a_i}\le d^2\chi^{3C}.
--   $$
--
--   The learning sequence is the one given by Lemma 5.5. Each step merges two current vertices, and each contributes either a fresh qudit (dimension $d$) or a residual subsystem of dimension $d^{q_j}\le d\,r_j\le d\chi^{C}$. Inserted into the sample bound (4.73) of the realisable learner, $\max_i r_i d^{a_i}\le d^2\chi^{3C}$ yields the copy complexity (5.13).
--
--   **Formalization Note** $\lceil\log_d r\rceil$ is `Nat.clog d r`, as in `aR`. The proof imports the platform theorem `AgnosticTNS.Aux.S5.lemma_5_5` (Lemma 5.5).
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Corollary 5.7, proof, Eqs. (5.14)–(5.17), p.42

import Mathlib
import Theorems.hex_e9.hex_b0.Thm_AgnosticTNS_Aux_S5_lemma_5_5
import Definitions.hex_25.hex_e1.Def_AgnosticTNS_Supplement_aR
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.C57

theorem contraction_resource_bounds {n : ℕ} (d χ : ℕ) (hd : 2 ≤ d) (hχ : 1 ≤ χ) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hn : 2 ≤ n) (steps : List (Finset (Fin n) × Finset (Fin n)))
    (hs : IsContractionSeq G steps) :
    ∃ Ls : LearningSequence n, Ls.L = n - 1 ∧ ∀ i,
      rr G χ Ls i ≤ χ ^ contrComplexity G steps ∧
      d ^ aR d Ls (rr G χ Ls) i ≤ d ^ 2 * χ ^ (2 * contrComplexity G steps) ∧
      rr G χ Ls i * d ^ aR d Ls (rr G χ Ls) i ≤ d ^ 2 * χ ^ (3 * contrComplexity G steps) := by sorry

end AgnosticTNS.Aux.C57
