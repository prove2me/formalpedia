-- Prove2me | Theorems.hex_9d.hex_d6.Thm_HypergraphUnreliability_FPRAS_Parse_isEncoding_iff
-- name    : HypergraphUnreliability.FPRAS.Parse.isEncoding_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:08:57.831742+00:00
-- url     : https://prove2.me/theorems/9dd6c5d2-b2ff-588a-b865-0a9f14aae7c3
-- title:
--   Characterization of encoded inputs
-- statement:
--   For every bit word $w$,
--   $$\mathrm{isEncoding}(w)=\mathrm{true}\iff \exists x,\ \mathrm{enc}(x)=w .$$
--
--   If $w=\mathrm{enc}(x)$, the parser returns the data of $x$, which is well formed and re-encodes to $w$. Conversely, well-formed data with $n\le|w|$ that re-encodes to $w$ is the data of an input whose encoding is $w$.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, §1.1 (p. 2), input conventions; encoding of definition HypergraphUnreliability_FPRAS_Instance and parser of definition HypergraphUnreliability_FPRAS_EncodingParser.

import Mathlib
import Definitions.hex_83.hex_10.Def_HypergraphUnreliability_FPRAS_EncodingParser

namespace HypergraphUnreliability.FPRAS

theorem Parse.isEncoding_iff (w : List Bool) :
    Parse.isEncoding w = true ↔ ∃ x : RawInstance, x.encode = w := by sorry

end HypergraphUnreliability.FPRAS
