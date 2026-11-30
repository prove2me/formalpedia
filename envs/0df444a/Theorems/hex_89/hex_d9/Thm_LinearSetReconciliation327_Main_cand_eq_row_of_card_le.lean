-- Prove2me | Theorems.hex_89.hex_d9.Thm_LinearSetReconciliation327_Main_cand_eq_row_of_card_le
-- name    : LinearSetReconciliation327.Main.cand_eq_row_of_card_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:15:02.974457+00:00
-- url     : https://prove2.me/theorems/89d91fa4-c6eb-5ae8-a6cf-a1fefffbe01e
-- title:
--   Pinsketch prefix decoding recovers a light row: $\mathrm{Cand}_j(i)=S_j$ when $|S_j|\le i$
-- statement:
--   Let $\mathbb F$ be a finite field of characteristic $2$ with an $\mathbb F_2$-basis $b$ of length $w$, and let $\iota:[N]\to\mathbb F^{*}$ be an injective address map into the nonzero field elements. For a row $j$ with $N_j$ positions, public random scalars $\alpha_{j,0},\dots,\alpha_{j,B-1}\in\mathbb F^{*}$, and a bit string $z$, write $W_a(z)\in\mathbb F$ for the field element whose coordinates in the basis $b$ are the bits $aw,\dots,aw+w-1$ of $z$, and write $P_m(S)=\sum_{v\in S}\iota(v)^m$ for the $m$-th power sum of a set $S$.
--
--   The candidate rule $\mathrm{Cand}_j(i)$ of the top-level row decoder (Algorithm 2) removes the scalars from the first $i$ words and returns the set $S\subseteq[N_j]$ of size at most $i$ with $P_{2a+1}(S)=\alpha_{j,a}^{-1}W_a(z)$ for all $a<i$, if one exists.
--
--   **Theorem.** Assume $d\ge 1$ and $i\le B$. If $S\subseteq[N_j]$ has $|S|\le i$ and the first $i$ words of $z$ are the true scaled Pinsketch words of $S$, i.e.
--
--   $$W_a(z)=\alpha_{j,a}\,P_{2a+1}(S)\qquad(0\le a<i),$$
--
--   then $\mathrm{Cand}_j(i)=S$.
--
--   This is the deterministic half of the row decoder's analysis: once a worker has seen at least $|S_j|$ correct words of its row, prefix decoding returns the true row, so all later predictions of that worker are correct. It rests on the Pinsketch injectivity of Proposition 2.1 (a set of size at most $i$ is determined by its first $i$ odd power sums), which makes the candidate unique.
--
--   **Formalization Note** The candidate is `TopParams.cand`, defined as the head of the list of all qualifying subsets; uniqueness is what makes it equal to `some S`.
-- source:
--   Wang et al., Linear Set Reconciliation with O(d) Additive Redundancy (mission #327 resource), Section 3.2 (row decoder, step 1 'Prefix decoding at word boundaries') and Section 6.1, Algorithm 2: 'If t_j <= a-1, Pinsketch deterministically returns C = S_j'.

import Mathlib
import Definitions.hex_a5.hex_b6.Def_LinearSetReconciliation327_Main_TopLevel

open Finset

theorem LinearSetReconciliation327.Main.cand_eq_row_of_card_le
    (P : LinearSetReconciliation327.Main.TopParams) (hd : 1 ≤ P.d)
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (hι : P.IsAddress ι)
    (j : ℕ) (α : Fin P.B → Fˣ) (z : List (ZMod 2)) (i : ℕ) (hi : i ≤ P.B)
    (S : Finset ℕ) (hS : S ⊆ range (LinearSetReconciliation327.Main.rowLen P.n P.d j))
    (hcard : S.card ≤ i)
    (hz : ∀ a : Fin P.B, a.val < i →
      P.wordOf b z a.val = (α a : F) * LinearSetReconciliation327.Main.TopParams.power ι (2 * a.val + 1) S) :
    P.cand b ι j α z i = some S := by sorry
