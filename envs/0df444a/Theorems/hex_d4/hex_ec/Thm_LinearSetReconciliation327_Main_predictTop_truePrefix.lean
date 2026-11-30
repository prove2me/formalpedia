-- Prove2me | Theorems.hex_d4.hex_ec.Thm_LinearSetReconciliation327_Main_predictTop_truePrefix
-- name    : LinearSetReconciliation327.Main.predictTop_truePrefix
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:31:50.179186+00:00
-- url     : https://prove2.me/theorems/d4ec6a79-c543-53b9-9fc1-785f52e4a921
-- title:
--   Algorithm 2: a worker whose row has at most $a$ elements predicts the true bit in word $a$
-- statement:
--   Let $\mathbb F$ be a finite field of characteristic $2$ with an $\mathbb F_2$-basis $b$ of length $w$, let $\iota:[N]\to\mathbb F^*$ be an injective address map, and fix row $j$ with public scalars $\alpha_{j,0},\dots,\alpha_{j,B-1}\in\mathbb F^*$. The top-level row code of a set $S\subseteq[N_j]$ is the bit string of length $\ell=Bw$ whose column $s=aw+k$ ($0\le k<w$) is bit $k$, in the basis $b$, of
--
--   $$\alpha_{j,a}\,P_{2a+1}(S),\qquad P_m(S)=\sum_{v\in S}\iota(v)^m .$$
--
--   Worker $j$ of Algorithm 2 sees the recovered prefix of its row. At column $s=aw+k$ it computes the candidate $\mathrm{Cand}_j(a)$ from the first $a$ words. It then predicts bit $k$ of $\alpha_{j,a}P_{2a+1}(\mathrm{Cand}_j(a))$, unless an earlier bit of word $a$ disagreed with the recovered bits.
--
--   **Theorem.** Assume $d\ge1$. Let $S\subseteq[N_j]$ and let $s=aw+k<\ell$ be a column with $|S|\le a$. If worker $j$ is given the true prefix of length $s$ of the row code of $S$, then it predicts exactly the true bit of column $s$:
--
--   $$\mathrm{Predict}_j\big(c_j(S)_{<s}\big)=c_j(S)_s .$$
--
--   This is the deterministic step of the top-level analysis: once $t_j=|S_j|\le a$, Pinsketch returns $C=S_j$. All bits of word $a$ then agree with the true word, so the worker never abstains and never errs in that column. Only rows with $t_j>a$ can cause abstentions ($U_s$) or wrong predictions ($V_s$).
--
--   **Formalization Note** The prediction rule is `TopParams.predictTop` and the row code is `(P.scheme b ι).code`; the prefix is `RowScheme.truePrefix`.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy (mission #327 resource), Section 3.2 (top-level row decoder, step 2 'Predict until the first mismatch': 'If t_j <= a-1, Pinsketch deterministically returns C = S_j, so worker j predicts word a and all subsequent words correctly') and Section 6.1, Algorithm 2.

import Mathlib
import Definitions.hex_a5.hex_b6.Def_LinearSetReconciliation327_Main_TopLevel

open Finset

theorem LinearSetReconciliation327.Main.predictTop_truePrefix
    (P : LinearSetReconciliation327.Main.TopParams) (hd : 1 ≤ P.d)
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (hι : P.IsAddress ι)
    (j : Fin P.d) (α : Fin P.B → Fˣ) (S : Finset ℕ)
    (hS : S ⊆ range (LinearSetReconciliation327.Main.rowLen P.n P.d j.val))
    (s : Fin P.ell) (hcard : S.card ≤ (P.wordIdx s).val) :
    P.predictTop b ι j.val α ((P.scheme b ι).truePrefix j α S s.val) =
      some ((P.scheme b ι).code j α S s) := by sorry
