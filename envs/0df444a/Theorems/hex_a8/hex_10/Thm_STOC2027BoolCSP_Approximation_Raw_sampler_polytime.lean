-- Prove2me | Theorems.hex_a8.hex_10.Thm_STOC2027BoolCSP_Approximation_Raw_sampler_polytime
-- name    : STOC2027BoolCSP.Approximation.Raw.sampler_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:50:54.229237+00:00
-- url     : https://prove2.me/theorems/a810fb8c-c15e-449b-9c78-2a164164f1df
-- title:
--   Sampler of Lemma 7.3 in polynomial time
-- statement:
--   The quantile sampler of Lemma 7.3 is computed in polynomial time.
--
--   There is a map $f$ from bit strings to rationals, computable in polynomial time by a multi-tape Turing machine, such that for every $b \ge 2$ and every string $s \in \{0,1\}^b$,
--   $$f(s) = \mathrm{samp}_b(s),$$
--   the rational output of the $b$-bit Gaussian quantile sampler of Lemma 7.3.
--
--   This is the running-time half of Lemma 7.3; the sample is produced in time polynomial in the number $b$ of random bits.
--
--   **Formalization Note** The sampler is `Sampler.sampleOut b s`; rationals are encoded in lowest terms (`Encoding.encRat`).
-- source:
--   Approximation and Even Arity Hardness for Boolean Constraint Satisfaction (mission resource paper), Section 7 (Implementation, pp. 12-16)

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline
import Definitions.hex_c2.hex_e7.Def_STOC2027BoolCSP_Approximation_SDPSolver
import Definitions.hex_09.hex_ea.Def_STOC2027BoolCSP_Approximation_ScoreFactor
import Definitions.hex_82.hex_92.Def_STOC2027BoolCSP_Approximation_Sampler
import Definitions.hex_e2.hex_4f.Def_STOC2027BoolCSP_Approximation_RawDataU

namespace STOC2027BoolCSP.Approximation.Raw

open Turing.MultiTapeTM

/-- The quantile sampler of Lemma 7.3 is computed in polynomial time from its random bits. -/
theorem sampler_polytime :
    ∃ f : List Bool → ℚ, ComputableInPolyTime f encBits Encoding.encRat ∧
      ∀ (b : ℕ), 2 ≤ b → ∀ s : Fin b → Bool, f (List.ofFn s) = Sampler.sampleOut b s := by sorry

end STOC2027BoolCSP.Approximation.Raw
