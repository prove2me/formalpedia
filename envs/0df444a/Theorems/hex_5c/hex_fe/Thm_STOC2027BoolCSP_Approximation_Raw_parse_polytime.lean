-- Prove2me | Theorems.hex_5c.hex_fe.Thm_STOC2027BoolCSP_Approximation_Raw_parse_polytime
-- name    : STOC2027BoolCSP.Approximation.Raw.parse_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:52:55.718514+00:00
-- url     : https://prove2.me/theorems/5cfe3263-0c9b-4d82-a680-dfbde9f2ff08
-- title:
--   Parsing the input of Theorem 1.1 in polynomial time
-- statement:
--   The input of Theorem 1.1 can be parsed in polynomial time.
--
--   There is a map $f$ from bit strings to pairs (raw instance, rational), computable in polynomial time by a multi-tape Turing machine, such that for every instance $I$ of Boolean Max-CSP and every rational $\varepsilon$,
--   $$f\big(\mathrm{code}(I,\varepsilon)\big) = (\mathrm{raw}(I), \varepsilon),$$
--   where $\mathrm{code}(I,\varepsilon)$ is the explicit input encoding of Theorem 1.1 (the variable list in unary, then for each constraint its arity, its scope, its explicit truth table and its weight, then $\varepsilon$), and $\mathrm{raw}(I)$ lists, for each constraint, its scope, its truth table and its weight.
--
--   **Formalization Note** `requestCode I ε` and `rawInst I`; raw data and encodings are those of `STOC2027BoolCSP_Approximation_RawDataU`.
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

/-- The request code `(I, ε)` is parsed into raw data in polynomial time. -/
theorem parse_polytime :
    ∃ f : List Bool → RawInst × ℚ, ComputableInPolyTime f encBits (encPair encRawInst Encoding.encRat) ∧
      ∀ (I : Instance) (ε : ℚ), f (requestCode I ε) = (rawInst I, ε) := by sorry

end STOC2027BoolCSP.Approximation.Raw
