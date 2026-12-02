-- Prove2me | Theorems.hex_4f.hex_35.Thm_QSampVerif_resampler_encoding_polytime
-- name    : QSampVerif.resampler_encoding_polytime
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-02T17:22:27.763612+00:00
-- url     : https://prove2.me/theorems/4f35ddc1-e3f8-589d-9ac6-4e321156df46
-- title:
--   Polynomial-time encoding of the padded resampling circuit
-- statement:
--   Let $C$ be a valid target circuit with $n$ wires and $m$ measured output wires. Append $m+1$ wires to hold the resampler's input, let wire $n$ be the output flag, and retain the original gates and measured output wires. Then one deterministic polynomial-time binary string function maps every valid target encoding to
--
--   $$
--   \left\langle 1^{n+m+1},\ \left\langle 1^n,1^{n+1},\ldots,1^{n+m}\right\rangle,\ \operatorname{encCirc}(C),\ 1^n,\ \operatorname{wireList}(C_{\mathrm{out}})\right\rangle.
--   $$
--
--   Tuples and wire lists use the mission's self-delimiting encodings, and polynomial time is in the length of the target encoding in the finite stack Turing machine model. The circuit and measured-wire fields can be copied because padding preserves their original wire indices.
-- source:
--   Chung, Cojocaru, Lee, Lin, Classical Verification of Quantum Sampling with Negligible Error, STOC 2027 submission (held version), Lemma 14.1 and its proof, p.184 (PDF 185), classical uniformity clause. https://prove2.me/theorems/8fa52982-be9a-431d-a19b-8080835eb555

import Definitions.hex_e0.hex_66.Def_QSampVerif_Resampler

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity

theorem resampler_encoding_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ C : TargetCircuit, C.Valid →
        f C.encode = tup [unary (C.n + (C.outW.length + 1)),
          tup (List.ofFn fun j : Fin (C.outW.length + 1) => unary (C.n + j.val)),
          encCirc C.circ, unary C.n, wireList C.outW] := by sorry

end QSampVerif
