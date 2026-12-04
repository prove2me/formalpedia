-- Prove2me | Theorems.hex_da.hex_84.Thm_VHC_YoungControl_gate_encoding_polytime
-- name    : VHC.YoungControl.gate_encoding_polytime
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:10:47.766101+00:00
-- url     : https://prove2.me/theorems/da845ef7-2cc7-5669-8e5d-5cdad13af5d7
-- title:
--   Polynomial-time encoding of the two-vertex graph reduction
-- statement:
--   A polynomial-time Cook transducer implements the two-vertex reduction on encoded graph instances and returns the empty word on malformed input.
-- source:
--   Supporting construction for Theorem 10 of Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, https://arxiv.org/abs/1811.05438. The two-vertex construction works directly with addition.

import Definitions.hex_1e.hex_6f.Def_VHC_IndependentMemberAdd
open VHC VHC.YoungControl

theorem VHC.YoungControl.gate_encoding_polytime : ∃ f : List Sym → List Sym, CookPvsNP.PolyTimeComputable f ∧
    (∀ x : MemberAddInput, f (Code.code x) = Code.code (gateInstance x)) ∧
    ∀ w, (¬ ∃ x : MemberAddInput, w = Code.code x) → f w = [] := by sorry
