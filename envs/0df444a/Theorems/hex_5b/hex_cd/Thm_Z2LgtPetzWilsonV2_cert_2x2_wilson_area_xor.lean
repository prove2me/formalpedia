-- Prove2me | Theorems.hex_5b.hex_cd.Thm_Z2LgtPetzWilsonV2_cert_2x2_wilson_area_xor
-- name    : Z2LgtPetzWilsonV2.cert_2x2_wilson_area_xor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:21:05.302471+00:00
-- url     : https://prove2.me/theorems/5bcd5cb3-d8dd-5b57-a74d-1be075b2b176
-- title:
--   Cert 2x2 wilson area xor: T17: Exact 2x2 Wilson-Loop Perimeter Cancellation Certificate over F2:
-- statement:
--   T17: Exact 2x2 Wilson-Loop Perimeter Cancellation Certificate over F2:
--       Flipping all 4 plaquettes (s = 15) cancels all 4 interior links (1, 4, 8, 9)
--       and excites all 8 outer perimeter links (0, 2, 3, 5, 6, 7, 10, 11).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Z2LgtPetzWilsonV2.cert_2x2_wilson_area_xor` from `src/lean/Z2LgtPetzWilsonV2.lean` (`ARR-2026-29YZ0PQA699GV8T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Petz Recoverability Versus Wilson-Loop Diagnostics in (2+1)D Z2 Lattice Gauge Theory: Exact Closed-Loop Duality, Geometric Collars Versus MPS Flux Cuts, and Ani", AIRR.SCIENCE record ARR-2026-29YZ0PQA699GV8T9, https://airr.science/papers/ARR-2026-29YZ0PQA699GV8T9/ — src/lean/Z2LgtPetzWilsonV2.lean#L377-L384

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem Z2LgtPetzWilsonV2.cert_2x2_wilson_area_xor :
    linkMask2x2 ⟨15, by decide⟩ =
      (1 <<< 0) + (1 <<< 2) + (1 <<< 3) + (1 <<< 5) +
      (1 <<< 6) + (1 <<< 7) + (1 <<< 10) + (1 <<< 11) := by sorry
