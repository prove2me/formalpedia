-- Prove2me | Theorems.hex_a3.hex_72.Thm_AMRangeAvoid_Characterization_Aux_polyTime_outlen
-- name    : AMRangeAvoid.Characterization.Aux.polyTime_outlen
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:14:26.138142+00:00
-- url     : https://prove2.me/theorems/a3727d9a-3baf-4c2a-b787-15c94a6447e1
-- title:
--   Polynomial-time maps have polynomially bounded output length
-- statement:
--   If $f:\{0,1\}^*\to\{0,1\}^*$ is computable in polynomial time, then there is a polynomial $q$ with natural coefficients such that
--
--   $$|f(x)|\le q(|x|)\qquad\text{for every }x.$$
--
--   A machine can write only a bounded number of symbols per step, so its output is bounded by a linear function of its running time and input length. This is needed when a polynomial-time reduction is composed with a verifier whose message lengths depend on the length of the reduced instance.
--
--   **Formalization Note** Polynomial time is `PolyTime` (Mathlib `TM2`).
-- source:
--   Zeyong Li, Derandomizing (Fragments of) Arthur–Merlin with Range Avoidance, STOC 2027 submission #502, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/502.pdf, §2 preamble, printed p.9 (PDF p.11): standard fact about polynomial-time transducers

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol

namespace AMRangeAvoid.Characterization.Aux

theorem polyTime_outlen {f : Bits → Bits} (hf : PolyTime f) :
    ∃ q : Polynomial ℕ, ∀ b, (f b).length ≤ q.eval b.length := by sorry

end AMRangeAvoid.Characterization.Aux
