-- Prove2me | Theorems.hex_a1.hex_0a.Thm_IPPComplexities_Unconditional_Diag_exists_test
-- name    : IPPComplexities.Unconditional.Diag.exists_test
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:46:42.229709+00:00
-- url     : https://prove2.me/theorems/a10ad3c2-fe9e-4cac-ae1d-9eea454a6520
-- title:
--   For all large $n$ a set of size $2^{n/4}$ escapes every short sampled verifier code
-- statement:
--   For a length $n$ and a mask $S<2^{2^n}$ (encoding the set $\{x<2^n : \text{bit}_x(S)=1\}$), $\mathrm{Test}(n,S)$ asserts (definition `IPPComplexities_Unconditional_DiagAlg`) that
--
--   1. the set has exactly $2^{\lfloor n/4\rfloor}$ elements, and
--   2. no code $r<2^{\mathrm{codeLen}(n)}$ (a list of sampled verifier trees of depth $\lfloor n/16\rfloor+1$) has an acceptance set $D_r$ of size at most $2^{\lfloor n/4\rfloor+\lfloor n/2\rfloor}$ containing the set.
--
--   There is $N_0$ such that for every $n\ge N_0$ some mask $S<2^{2^n}$ satisfies $\mathrm{Test}(n,S)$.
--
--   This is the counting step of the proof of Theorem 1.1: the number of codes is far smaller than the ratio between the number of $2^{n/4}$-subsets of $\{0,1\}^n$ and the number of such subsets of any set of size $2^{n/4+n/2}$.
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, proof of Theorem 1.1 (pp. 8–9), counting argument for the existence of $\Pi_n$

import Definitions.hex_58.hex_da.Def_IPPComplexities_Unconditional_DiagLang
import Definitions.hex_21.hex_fc.Def_IPPComplexities_Unconditional_DiagCode

namespace IPPComplexities.Unconditional.Diag

/-- For all large lengths some mask passes the test (counting argument). -/
theorem exists_test : ∃ N0 : ℕ, ∀ n, N0 ≤ n → ∃ S < 2 ^ 2 ^ n, Test n S := by sorry

end IPPComplexities.Unconditional.Diag
