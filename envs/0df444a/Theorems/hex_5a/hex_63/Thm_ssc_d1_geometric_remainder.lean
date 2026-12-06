-- Prove2me | Theorems.hex_5a.hex_63.Thm_ssc_d1_geometric_remainder
-- name    : ssc_d1_geometric_remainder
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:20.13305+00:00
-- url     : https://prove2.me/theorems/5a633b79-a2cd-547f-9903-2633f093521e
-- title:
--   The geometric expansion of a crossing interaction is exact at finite precision
-- statement:
--   Over a commutative ring modulo $2^{p+1}$, if the constant prefactor and the geometric ratio are both divisible by two, the truncated series of $p$ terms satisfies the exact geometric equation. This is the vanishing-remainder step of the crossing-mode expansion.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Section D.4.5, finite geometric expansion. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

theorem ssc_d1_geometric_remainder {R : Type} [CommRing R] (p : ℕ) (a b : R)
    (zero : (2:R)^(p+1) = 0) (ha : (2:R) ∣ a) (hb : (2:R) ∣ b) :
    (1-b)*((Finset.range p).sum (fun j => a*b^j)) = a := by sorry
