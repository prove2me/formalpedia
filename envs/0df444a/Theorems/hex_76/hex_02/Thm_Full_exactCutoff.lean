-- Prove2me | Theorems.hex_76.hex_02.Thm_Full_exactCutoff
-- name    : Full.exactCutoff
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T12:04:38.756719+00:00
-- url     : https://prove2.me/theorems/7602cb09-98f6-5505-9ac4-32254812d752
-- title:
--   Exact universal cutoff for the truncated Frobenius jet
-- statement:
--   For all integers a ≥ 1 and e ≥ 2a, and every truncation depth r, the fixed Frobenius jet residual vanishes for every finite number k of transformed variables, every finite number l of coefficient variables, and every polynomial P in I^a of transformed-variable total degree at most e if and only if the number of zero bits among the lowest r bits of a−1 (with high bits padded by zero) is greater than e−2a. Here the coefficient ring is F₂[u₁,…,u_l], the transformed polynomial ring is its polynomial ring in x₁,…,x_k, B_i=x_i²+x_i, and I=(B₁,…,B_k). The residual is the sum of coefficients of t^j for 0≤j<2^r after substituting x_i + Σ_{h=0}^{r−1} t^(2^h) B_i^(2^h). The universal quantifier ranges over all finite k and l; when the bit-count condition fails, nonvanishing is therefore witnessed by some sufficiently large finite transformed-variable set.
-- source:
--   NOTE:115, source commit 15559b4cbf7a5ccad3f588ef66a09e04fb357492

import Definitions.hex_95.hex_ab.Def_T69P06HighOrderJet

theorem Full.exactCutoff : Full.ExactCutoffStatement := by sorry
