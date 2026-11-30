-- Prove2me | Theorems.hex_5d.hex_6e.Thm_HypergraphUnreliability_FPRAS_Parse_totalBitsData_polytime
-- name    : HypergraphUnreliability.FPRAS.Parse.totalBitsData_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:12:31.02413+00:00
-- url     : https://prove2.me/theorems/5d6efc25-8ffb-4415-bfb8-724f6c3fee2f
-- title:
--   The sampler's bit budget is polynomial-time computable from plain data
-- statement:
--   The bit budget of the discrete protected-pair sampler, computed from plain input data $d$ as
--   $$r\,S\,n^2\cdot 2mL\,Q,\qquad L=n\beta+n,\ \ \beta=\sum_e(\mathrm{size}(b_e)+2),\ \ Q=\mathrm{size}(64Lm c_\varepsilon),\ \ S=512\tbinom n2c_\varepsilon^2+1,\ \ r=2\,\mathrm{size}(\delta_2)+1,$$
--   with $c_\varepsilon=\lfloor(\varepsilon_2+\varepsilon_1-1)/\varepsilon_1\rfloor$, is computable in polynomial time by a multi-tape Turing machine, with the result written in binary.
--
--   All operations are binary additions, subtractions, multiplications, divisions, powers with exponent $2$, and bit lengths, so their results have polynomial length.
--
--   **Formalization Note.** Polynomial time is Complexitylib's tidy multi-tape certificate `Turing.MultiTapeTM.ComputableTidilyInPolyTime`; words are encoded as themselves (`encBits`), Booleans by `encBool`, natural numbers in binary (`encNat`), and plain data by `Parse.encRawData` (framed pairs and lists).
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §1.1 (p. 2), input conventions; encoding of definition HypergraphUnreliability_FPRAS_Instance and parser of definition HypergraphUnreliability_FPRAS_EncodingParser.

import Mathlib
import Definitions.hex_83.hex_10.Def_HypergraphUnreliability_FPRAS_EncodingParser
import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime

namespace HypergraphUnreliability.FPRAS

theorem Parse.totalBitsData_polytime :
    Turing.MultiTapeTM.ComputableTidilyInPolyTime Parse.totalBitsData Parse.encRawData
      Turing.MultiTapeTM.encNat := by sorry

end HypergraphUnreliability.FPRAS
