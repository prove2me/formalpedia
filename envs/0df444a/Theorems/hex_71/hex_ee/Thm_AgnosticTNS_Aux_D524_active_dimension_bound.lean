-- Prove2me | Theorems.hex_71.hex_ee.Thm_AgnosticTNS_Aux_D524_active_dimension_bound
-- name    : AgnosticTNS.Aux.D524.active_dimension_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:18:24.702954+00:00
-- url     : https://prove2.me/theorems/71eee957-cb7b-52b4-8aa4-e6c4073b0072
-- title:
--   Active dimension from a contraction sequence: $d^{a^{\mathrm{agn}}_i}\le 2048^2d^2n^4\chi^{2C}/u^4$
-- statement:
--   This is Eq. (5.24) in the proof of Corollary 5.9: the running-time bound of the agnostic learner driven by a contraction sequence.
--
--   Let $G=([n],E)$ be a connected simple graph with $n\ge2$, let $d\ge2$, $\chi\ge1$ and $0<\epsilon\le1$, $\vartheta>0$, write $u=\min\{\epsilon,\vartheta\}$, and let a contraction sequence of complexity $C$ be given. Then there is a learning sequence for $G$ of length $L=n-1$ (the one of Lemma 5.5) such that every active subsystem bound $a^{\mathrm{agn}}_i=|F_i|+\sum_{j\in I_i}p_j$ of Algorithm 1 satisfies
--
--   $$
--   d^{\,a^{\mathrm{agn}}_i}\ \le\ d^{2p_C}\ \le\ \frac{2048^2\,d^2\,n^4\,\chi^{2C}}{u^4}.
--   $$
--
--   Hence the active Hilbert-space dimension, and with it the running time from Proposition 3.10, is polynomial in $n$, $d$, $\chi^C$ and $1/u$.
--
--   **Formalization Note** The proof imports the platform theorem `AgnosticTNS.Aux.C59.agnostic_contraction_params` ($a^{\mathrm{agn}}_i\le 2p_C$ with $p_C=\max\{1,\lceil\log_d(2048n^2\chi^C/u^2)\rceil\}$) and uses $d^{p_C}\le d\cdot 2048n^2\chi^C/u^2$. That last bound needs the argument of the logarithm to be at least $1$, which follows from $u\le\epsilon\le1$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Corollary 5.9, proof, Eq. (5.24), p.43

import Mathlib
import Theorems.hex_6f.hex_d7.Thm_AgnosticTNS_Aux_C59_agnostic_contraction_params
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.D524

theorem active_dimension_bound {n : ℕ} (d χ : ℕ) (hd : 2 ≤ d) (hχ : 1 ≤ χ) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hn : 2 ≤ n) (steps : List (Finset (Fin n) × Finset (Fin n)))
    (hs : IsContractionSeq G steps) (ε ϑ : ℝ) (hε : 0 < ε) (hϑ : 0 < ϑ) (hε1 : ε ≤ 1) :
    ∃ Ls : LearningSequence n, Ls.L = n - 1 ∧ ∀ i,
      ((d ^ aAgn d G χ Ls ε ϑ i : ℕ) : ℝ) ≤
        2048 ^ 2 * (d : ℝ) ^ 2 * (n : ℝ) ^ 4 * ((χ : ℝ) ^ contrComplexity G steps) ^ 2 /
          (min ε ϑ) ^ 4 := by sorry

end AgnosticTNS.Aux.D524
