-- Prove2me | Theorems.hex_52.hex_a3.Thm_STOC2027BoolCSP_Approximation_tape_block_average
-- name    : STOC2027BoolCSP.Approximation.tape_block_average
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:03:20.494507+00:00
-- url     : https://prove2.me/theorems/52a37dea-6486-4e1b-a4d9-82c8475ce134
-- title:
--   Tape blocks give independent sampler calls
-- statement:
--   Let $\mathrm{out}:\{0,1\}^b\to\mathbb Q$ be a sampler using $b$ random bits, and let $\mathcal L_b$ be its seed law, the law of $\mathrm{out}(s)$ for $s$ uniform on $\{0,1\}^b$. Cut a tape $s\in\{0,1\}^R$ into consecutive blocks of $b$ bits and set $\tilde Z_j=\mathrm{out}(s_{jb},\dots,s_{jb+b-1})$ for $j=0,\dots,N-1$, where $Nb\le R$. Then for every measurable $F:\mathbb R^N\to\mathbb R$,
--   $$\frac1{2^R}\sum_{s\in\{0,1\}^R}F(\tilde Z_0,\dots,\tilde Z_{N-1})=\int F\,d\mathcal L_b^{\otimes N}.$$
--
--   That is, under a uniformly random tape the $N$ sampler calls of Section 7.4 are independent with the seed law of Lemma 7.3, which is what allows the coupling of Lemma 7.3 to be applied coordinatewise.
-- source:
--   Approximation and Even Arity Hardness for Boolean Constraint Satisfaction (Zheng-He-Xie), mission paper, Section 7.4, p. 19 (independent sampler calls, with Lemma 7.3)

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine

open MeasureTheory ProbabilityTheory

namespace STOC2027BoolCSP.Approximation

/-- Section 7.4, printed p. 19 (independent sampler calls): if a uniformly random tape of `R`
bits is cut into consecutive `b`-bit blocks and the sampler `out` is applied to the first `N`
blocks (`N b ≤ R`), the resulting vector `(Z̃_0, …, Z̃_{N-1})` has independent coordinates with
the seed law of `out`: the average of any measurable `F` over all `2^R` tapes equals its integral
against the product of `N` copies of the seed law. -/
theorem tape_block_average (N b R : ℕ) (hR : N * b ≤ R) (out : (Fin b → Bool) → ℚ)
    (F : (Fin N → ℝ) → ℝ) (hF : Measurable F) :
    (∑ s : Fin R → Bool, F (fun j => ((out (tapeBlock (List.ofFn s) b j) : ℚ) : ℝ))) / 2 ^ R =
      ∫ z, F z ∂(Measure.pi fun _ : Fin N => seedLaw b out) := by
  sorry

end STOC2027BoolCSP.Approximation
