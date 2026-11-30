-- Prove2me | Theorems.hex_86.hex_19.Thm_WeightedCache3SUMRefinement_bound_19202794081847461
-- name    : WeightedCache3SUMRefinement.bound_19202794081847461
-- status  : Open
-- author  : @Max Petersen
-- created : 2026-11-28T15:56:22.69706+00:00
-- url     : https://prove2.me/theorems/86195e6d-a367-4454-afeb-9133ed1ccc6c
-- title:
--   Deterministic 3SUM in $O(n^{1.9202794081847461})$ word-RAM steps
-- statement:
--   For every fixed natural magnitude exponent $\kappa$, there exist a finite deterministic word-RAM program $P$, a natural constant $b$, and a time bound $T(n)=O(n^{1.9202794081847461})$. For every input size $n$, input of $n$ integers of magnitude at most $n^\kappa$, and word width $W\ge b(\lfloor\log_2 n\rfloor+1)$, the program halts within $T(n)$ steps and accepts exactly when three pairwise distinct positions sum to zero. Repeated values at distinct positions are allowed.
--
--   The exponent is the exact rational `19202794081847461/10000000000000000`. The statement uses the campaign's existing word-RAM and 3SUM definitions.
-- source:
--   https://arxiv.org/abs/2610.06783v1; Theorem 22, second bound using Corollary 26; https://github.com/anthropics/formal-math/blob/e1a4e6508154ea59f030480661590a9fe3018011/3sum-apsp/EndStatement.lean#L88-L97; EndStatement.Theorem_22_3SUM.

import Definitions.hex_ee.hex_b1.Def_TrulySubcubicAPSP_SourceSpecification

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem WeightedCache3SUMRefinement.bound_19202794081847461 :
    EndStatement.ThreeSum.SolvedInTime 1.9202794081847461 := by sorry
