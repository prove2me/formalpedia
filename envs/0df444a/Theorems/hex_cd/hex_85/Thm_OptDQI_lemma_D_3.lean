-- Prove2me | Theorems.hex_cd.hex_85.Thm_OptDQI_lemma_D_3
-- name    : OptDQI.lemma_D_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:37.417339+00:00
-- url     : https://prove2.me/theorems/cd85aa33-8ddc-5ddb-99b1-b85a66b708b3
-- title:
--   Lemma D.3 — cycles per iteration $T_i=2d_i+s_i+d_{i-1}+2$
-- statement:
--   Let $A,B$ be polynomials over a finite field with $\deg B<\deg A$. If the PEEA performs iteration $i\ge1$, the number of cycles of iteration $i$ in the optimized synchronized implementation, i.e. the sum of the durations of its four stages, is
--
--   $$
--   T_i=2d_i+s_i+d_{i-1}+2.
--   $$
--
--   Summing over iterations gives the total cost function of Lemma D.4.
--
--   Differences from the source:
--   - encoding: "iteration $i$" / "$k$ iterations" of the PEEA → hypotheses $\deg B<\deg A$ and $R_0,\dots,R_{k-1}\ne0$; reason: exactly the conditions under which those iterations are performed (division by a nonzero $R_{i-1}$); same instances
--   - encoding: $\deg 0=-1$, remainders $R_{-1}=A$, $R_0=B$, $R_i$ → integer degree `degZ` with `degZ 0 = -1`; `peeaSeq A B j` is $R_{j-1}$; reason: Lean index shift and the paper's degree convention; same instances
--   - encoding: stage durations: length of $Q_i$, $s_i$, $d_{i-1}$, length of $Q_i$ → `stage1`–`stage4`, the length of $Q_i$ being its number of coefficients `natDegree + 1`; reason: the cycle model of the proof of Lemma D.3; the formula for $T_i$ is not part of the definition
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 49, Lemma D.3 and its proof

import Mathlib
import Definitions.hex_81.hex_b7.Def_OptDQI_PEEA

namespace OptDQI

open Polynomial

/-- Lemma D.3 (Cost Per Iteration; arXiv:2510.10967v2, p. 49). For polynomials $A, B$ over a finite field
with $\deg B < \deg A$, if iteration $i \ge 1$ of the PEEA is performed ($R_0, \dots, R_{i-1} \ne 0$), the
number of cycles of iteration $i$ in the optimized synchronized implementation — the sum of its four stage
durations — is $T_i = 2 d_i + s_i + d_{i-1} + 2$. -/
theorem lemma_D_3 {F : Type*} [Field F] [Fintype F] (A B : F[X]) (hAB : degZ B < degZ A)
    (i : ℕ) (hi : 1 ≤ i) (hrun : ∀ j < i, peeaSeq A B (j + 1) ≠ 0) :
    iterCycles A B i = 2 * quotDeg A B i + degRed A B i + quotDeg A B (i - 1) + 2 := by sorry

end OptDQI
