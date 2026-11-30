-- Prove2me | Theorems.hex_52.hex_bc.Thm_HypergraphUnreliability_FPRAS_Parse_parseData_polytime
-- name    : HypergraphUnreliability.FPRAS.Parse.parseData_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:12:08.753931+00:00
-- url     : https://prove2.me/theorems/52bcf628-7aa1-48d6-9f06-9d72cc95428c
-- title:
--   Parsing an encoded input is polynomial-time
-- statement:
--   The total parser $\mathrm{parseData}$, which reads plain data
--   $$d=(n,\ [(V_i,a_i,b_i)]_{i\le m},\ (\varepsilon_1,\varepsilon_2),\ (\delta_1,\delta_2))$$
--   from an arbitrary bit word, is computable in polynomial time by a multi-tape Turing machine.
--
--   The parser first splits the word into self-delimiting number codes, one code per round, for as many rounds as the word has bits. It then reads the vertex count, skips the vertex list, and reads the edges one per round with every count capped by the number of remaining tokens. Each round is polynomial and the intermediate states stay polynomially long. This is the front end of every polynomial-time computation on inputs of Theorem 1.1.
--
--   **Formalization Note.** Polynomial time is Complexitylib's tidy multi-tape certificate `Turing.MultiTapeTM.ComputableTidilyInPolyTime`; words are encoded as themselves (`encBits`), Booleans by `encBool`, natural numbers in binary (`encNat`), and plain data by `Parse.encRawData` (framed pairs and lists).
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §1.1 (p. 2), input conventions; encoding of definition HypergraphUnreliability_FPRAS_Instance and parser of definition HypergraphUnreliability_FPRAS_EncodingParser.

import Mathlib
import Definitions.hex_83.hex_10.Def_HypergraphUnreliability_FPRAS_EncodingParser
import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime

namespace HypergraphUnreliability.FPRAS

theorem Parse.parseData_polytime :
    Turing.MultiTapeTM.ComputableTidilyInPolyTime Parse.parseData Turing.MultiTapeTM.encBits
      Parse.encRawData := by sorry

end HypergraphUnreliability.FPRAS
