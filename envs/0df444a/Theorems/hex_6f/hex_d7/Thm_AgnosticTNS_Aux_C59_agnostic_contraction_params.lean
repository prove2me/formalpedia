-- Prove2me | Theorems.hex_6f.hex_d7.Thm_AgnosticTNS_Aux_C59_agnostic_contraction_params
-- name    : AgnosticTNS.Aux.C59.agnostic_contraction_params
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:01:49.717504+00:00
-- url     : https://prove2.me/theorems/6fd7b7bf-d3bb-5519-8dcb-2399918ed859
-- title:
--   Agnostic parameters from a contraction sequence: $p_i\le p_C$, $a^{\mathrm{agn}}_i\le 2p_C$
-- statement:
--   This is the parameter estimate in the proof of Corollary 5.9 (agnostic tomography from a contraction sequence).
--
--   Let $G=([n],E)$ be a connected simple graph with $n\ge2$, let $d\ge2$, $\chi\ge1$ and $\epsilon,\vartheta>0$, write $u=\min\{\epsilon,\vartheta\}$, and let a contraction sequence of complexity $C$ be given. Put
--   $$
--   p_C:=\max\Bigl\{1,\Bigl\lceil\log_d\frac{2048\,n^2\chi^{C}}{u^2}\Bigr\rceil\Bigr\}.
--   $$
--   Then there is a learning sequence for $G$ of length $L=n-1$ such that the parameters of Algorithm 1 satisfy, at every step $i$:
--
--   1. $\Lambda_i=\lceil 64r_i/\alpha^2\rceil\le\lceil 2048\,n^2\chi^C/u^2\rceil$, where $\alpha=u/(4L)$ and $r_i=\chi^{|\mathrm{cut}_G(S_i)|}$;
--   2. $p_i=\max\{1,\lceil\log_d\Lambda_i\rceil\}\le p_C$;
--   3. $a^{\mathrm{agn}}_i=|F_i|+\sum_{j\in I_i}p_j\le 2p_C$.
--
--   The learning sequence is the one of Lemma 5.5. Each step combines two current vertices, each contributing one fresh qudit or a residual subsystem of at most $p_C$ qudits. With Theorem 3.6 these bounds give the copy complexity (5.21).
--
--   **Formalization Note** $\lceil\log_d x\rceil$ for real $x>0$ is written `Nat.clog d ⌈x⌉₊`, the least $k$ with $x\le d^k$. The proof imports the platform theorem `AgnosticTNS.Aux.S5.lemma_5_5` (Lemma 5.5).
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Corollary 5.9, Eq. (5.22) and proof, Eq. (5.23), p.43

import Mathlib
import Theorems.hex_e9.hex_b0.Thm_AgnosticTNS_Aux_S5_lemma_5_5
import Definitions.hex_d7.hex_8b.Def_AgnosticTNS_aAgn
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.C59

theorem agnostic_contraction_params {n : ℕ} (d χ : ℕ) (hd : 2 ≤ d) (hχ : 1 ≤ χ) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hn : 2 ≤ n) (steps : List (Finset (Fin n) × Finset (Fin n)))
    (hs : IsContractionSeq G steps) (ε ϑ : ℝ) (hε : 0 < ε) (hϑ : 0 < ϑ) :
    ∃ Ls : LearningSequence n, Ls.L = n - 1 ∧ ∀ i,
      LambdaP G χ Ls ε ϑ i ≤
        ⌈2048 * (n : ℝ) ^ 2 * ((χ ^ contrComplexity G steps : ℕ) : ℝ) / (min ε ϑ) ^ 2⌉₊ ∧
      pP d G χ Ls ε ϑ i ≤ max 1 (Nat.clog d
        ⌈2048 * (n : ℝ) ^ 2 * ((χ ^ contrComplexity G steps : ℕ) : ℝ) / (min ε ϑ) ^ 2⌉₊) ∧
      aAgn d G χ Ls ε ϑ i ≤ 2 * max 1 (Nat.clog d
        ⌈2048 * (n : ℝ) ^ 2 * ((χ ^ contrComplexity G steps : ℕ) : ℝ) / (min ε ϑ) ^ 2⌉₊) := by sorry

end AgnosticTNS.Aux.C59
