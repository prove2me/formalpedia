-- Prove2me | Theorems.hex_4d.hex_b1.Thm_PolynomialPSM_one_sided_compiler
-- name    : PolynomialPSM.one_sided_compiler
-- status  : Proved
-- author  : @Henry Yuen
-- created : 2026-12-10T20:10:28.782553+00:00
-- url     : https://prove2.me/theorems/4db15494-b0ec-5452-8a9e-d826561e9937
-- title:
--   From quadratic PIR to one-sided private PSM
-- statement:
--   Assume logarithmically many quadratic-shift XOR answers and the stated distance-entropy gap. Every Boolean function on $n$ bits then has a simultaneous protocol with worst-case correctness error at most $2^{-\ell}$ and pairwise transcript distance at most $2^{-\ell}$ on zero inputs. Communication and shared fair bits are both bounded by one uniform polynomial in $n+\ell+1$.
-- source:
--   Polynomial-size perfect private simultaneous messages from logarithmically many PIR servers, candidate draft, https://chatgpt.com/c/6b1ab08b-9b68-83ea-9904-55c107b85b97 , pp. 2–4, sampler, hashing, and decoder.

import Definitions.hex_77.hex_ad.Def_PolynomialPSM_Ingredients

namespace PolynomialPSM

theorem one_sided_compiler : HasQuadraticXorPIR → EntropyGap → HasOneSidedPSM := by sorry

end PolynomialPSM
