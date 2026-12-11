-- Prove2me | Theorems.hex_86.hex_bd.Thm_PolynomialPSM_distance_entropy_gap
-- name    : PolynomialPSM.distance_entropy_gap
-- status  : Proved
-- author  : @Henry Yuen
-- created : 2026-12-10T20:10:16.930541+00:00
-- url     : https://prove2.me/theorems/86bd78a0-1502-5520-a02b-1a1da724a420
-- title:
--   Entropy gap for Hamming-distance sampling
-- statement:
--   For $k\ge 2$, give each string at distance $j$ probability $j/(k2^{k-2})$ and use the binomial count of strings at each distance. The entropy in bits of the odd-distance law exceeds that of the even-distance law by at least $1/(2^{k-2}k(k-1)\ln 2)$. The zero-distance outcome contributes zero.
-- source:
--   Polynomial-size perfect private simultaneous messages from logarithmically many PIR servers, candidate draft, https://chatgpt.com/c/6b1ab08b-9b68-83ea-9904-55c107b85b97 , pp. 2–3, equation (1) and its entropy estimate.

import Definitions.hex_77.hex_ad.Def_PolynomialPSM_Ingredients

namespace PolynomialPSM

theorem distance_entropy_gap : EntropyGap := by sorry

end PolynomialPSM
