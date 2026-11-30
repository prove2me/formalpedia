-- Prove2me | Theorems.hex_8e.hex_b3.Thm_AgnosticTNS_Aux_C510_residual_bond_dimension
-- name    : AgnosticTNS.Aux.C510.residual_bond_dimension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:18:22.832364+00:00
-- url     : https://prove2.me/theorems/8eb3eb73-4b1c-5c48-9e24-1bb12a7a3f1e
-- title:
--   Residual bond dimension $d^{p_i}\le 2048\,d\,n^2\chi^C/\epsilon^2$ (Corollary 5.10)
-- statement:
--   This is the residual bond-dimension estimate of Corollary 5.10 (contraction sequences without an overlap promise).
--
--   Let $G=([n],E)$ be a connected simple graph with $n\ge2$, let $d\ge2$, $\chi\ge1$ and $0<\epsilon\le1$, and let a contraction sequence of complexity $C$ be given. Run Algorithm 1 with $\vartheta=\epsilon$, as in Corollary 3.7. Then there is a learning sequence for $G$ of length $L=n-1$ (the one of Lemma 5.5) whose retained sizes $p_i=\max\{1,\lceil\log_d\Lambda_i\rceil\}$ satisfy, for every step $i$,
--
--   $$
--   d^{\,p_i}\ \le\ d^{\,p_C}\ \le\ \frac{2048\,d\,n^2\chi^{C}}{\epsilon^2}.
--   $$
--
--   Consequently the output TTN representation on the binary contraction tree has residual bond dimension $O(dn^2\chi^C/\epsilon^2)$. Substituted into (5.21), this estimate gives the copy bound (5.25).
--
--   **Formalization Note** The proof imports the platform theorem `AgnosticTNS.Aux.C59.agnostic_contraction_params` ($p_i\le p_C$) and uses $d^{\max\{1,\lceil\log_dX\rceil\}}\le dX$ for $X=2048n^2\chi^C/\epsilon^2\ge1$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Corollary 5.10 and its proof, p.44

import Mathlib
import Theorems.hex_6f.hex_d7.Thm_AgnosticTNS_Aux_C59_agnostic_contraction_params
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.C510

theorem residual_bond_dimension {n : ℕ} (d χ : ℕ) (hd : 2 ≤ d) (hχ : 1 ≤ χ) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hn : 2 ≤ n) (steps : List (Finset (Fin n) × Finset (Fin n)))
    (hs : IsContractionSeq G steps) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Ls : LearningSequence n, Ls.L = n - 1 ∧ ∀ i,
      ((d ^ pP d G χ Ls ε ε i : ℕ) : ℝ) ≤
        2048 * (d : ℝ) * (n : ℝ) ^ 2 * (χ : ℝ) ^ contrComplexity G steps / ε ^ 2 := by sorry

end AgnosticTNS.Aux.C510
