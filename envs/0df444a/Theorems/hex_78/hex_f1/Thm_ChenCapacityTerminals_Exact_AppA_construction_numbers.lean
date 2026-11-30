-- Prove2me | Theorems.hex_78.hex_f1.Thm_ChenCapacityTerminals_Exact_AppA_construction_numbers
-- name    : ChenCapacityTerminals.Exact.AppA.construction_numbers
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:59:54.665215+00:00
-- url     : https://prove2.me/theorems/78f149b5-ac7d-4507-be27-a09ba4bfccbb
-- title:
--   Proposition A.1: $W=64d+4096$, $kA<b^2W$, $b(d+127)<A/32$, $e\le A/32$, $16de>\lambda$
-- statement:
--   These are the numerical facts behind the construction of Proposition A.1.
--
--   Let $d=4k$ with $k\ge 128$ (so $d\ge 512$). Use $k=d/4$ target clusters of $b=d-1$ vertices each and $c=64$ anchors with odd offsets $h=1,3,\dots,127$. Put
--   $$z_h=d+h,\qquad W=\sum_h z_h,\qquad A=bW-c,\qquad\lambda=kA,\qquad e=\left\lfloor\frac{\lambda}{16d}\right\rfloor+1 .$$
--   Then:
--
--   1. $W=64d+4096$;
--   2. $kA<b^2W$, so a nonempty proper union of clusters, which receives a whole matching for each offset, costs more than $\lambda=kA$;
--   3. $32\,b(d+127)<A$, so every external individual tail sends less than $A/32$ into a target cluster;
--   4. $e=\lfloor A/64\rfloor+1$;
--   5. $32\,e\le A$, that is, $e\le A/32$;
--   6. $\lambda<16de$, so a side containing a whole padding pair and none of its supporters pays $16de>\lambda$.
--
--   These are the inequalities "$b^2W>kA$, since $b>k$", "$b(d+127)<A/32$", "$e=\lfloor A/64\rfloor+1\le A/32$" and "$16de>\lambda$" used in the uniqueness and tie-exposure arguments of Appendix A.
--
--   **Formalization Note.** All quantities are natural numbers, with truncated subtraction for $b$ and $A$; the hypotheses make both subtractions exact.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix A, proof of Proposition A.1 (definitions of z_h, W, A, λ, e; 'These matchings cost at least b²W > kA, since b > k'; 'sends at most b(d + 127) < A/32'; 'e = ⌊A/64⌋ + 1 ≤ A/32'; 'pays 16de > λ').

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.AppA

open Finset in
theorem construction_numbers (k d b W A : ℕ) (hk : 128 ≤ k) (hd : d = 4 * k) (hb : b = d - 1)
    (hW : W = (range 64).sum fun j => d + (2 * j + 1)) (hA : A = b * W - 64) :
    W = 64 * d + 4096 ∧ k * A < b ^ 2 * W ∧ 32 * (b * (d + 127)) < A ∧
      k * A / (16 * d) + 1 = A / 64 + 1 ∧ 32 * (A / 64 + 1) ≤ A ∧
      k * A < 16 * d * (k * A / (16 * d) + 1) := by sorry

end ChenCapacityTerminals.Exact.AppA
