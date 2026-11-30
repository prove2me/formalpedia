-- Prove2me | Theorems.hex_cc.hex_6e.Thm_StudentTeacher976_Adaptivity_padded_parallel_alternation
-- name    : StudentTeacher976.Adaptivity.padded_parallel_alternation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:46:24.145377+00:00
-- url     : https://prove2.me/theorems/cc6e8a88-4966-53ef-853f-11d7c05fe1fd
-- title:
--   Packing parallel alternating certificates preserves the alternation pattern
-- statement:
--   Let $N\ge0$ be a finite number of statements. For each $j<N$, let $\ell_j$ be a list of nonnegative word lengths, let $B$ be a common list of lengths with $\ell_{j,k}\le B_k$ coordinatewise, and let $V_j$ be an arbitrary predicate on lists of binary words. All length lists have the same number of blocks. Write $A_b(\ell;V)$ for exact-length alternating quantification with starting polarity $b$, where $b=1$ starts existentially and $b=0$ starts universally.
--
--   For a list $Y$ of packed words, define $\pi_j(Y)_k$ by taking the $j$th block of length $B_k$ from $Y_k$ and then retaining its first $\ell_{j,k}$ bits. Then
--
--   $$
--   \bigl(\forall j<N,\ A_b(\ell_j;V_j)\bigr)
--   \quad\Longleftrightarrow\quad
--   A_b(NB;\ Y\mapsto\forall j<N,\ V_j(\pi_j(Y))).
--   $$
--
--   Here $NB$ multiplies every block length by $N$. The number and polarity of alternations are unchanged. The equivalence includes $N=0$, empty block lists, zero-length blocks, and either starting polarity.
--
--   This is the logical certificate-packing step in the oracle-to-alternation proof. When the number of parallel checks and the common block lengths are polynomially bounded, their packed block lengths remain polynomially bounded.
-- source:
--   Arora–Barak, Computational Complexity: A Modern Approach, web draft2007-01-08, https://theory.cs.princeton.edu/complexity/phchap.pdf, §5.5 Theorem5.15 proof, printed pp.98–99/PDF10–11: combine the certificates for all oracle-answer checks into shared alternating blocks. Exact-length padding follows §5.2 Definition5.4, printed p.93/PDF5. Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp.6–7 and the relativized §3.1 computation interfaces. This is the explicit finite logical packing identity used in the standard hierarchy bridge.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle

theorem StudentTeacher976.Adaptivity.padded_parallel_alternation (N : ℕ) (short : Fin N → List ℕ) (long : List ℕ)
    (hrel : ∀ j,List.Forall₂ (·≤·) (short j) long) (b : Bool)
    (V : Fin N → List Word → Prop) :
    (∀ j,AvgPHETH.AltLen (short j) b (V j)) ↔
      AvgPHETH.AltLen (long.map (fun B => N*B)) b
        (fun ys => ∀ j,V j (List.zipWith (fun n w => w.take n) (short j)
          (List.zipWith (fun B w => (w.drop (j.val*B)).take B) long ys))) := by sorry
