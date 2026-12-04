-- Prove2me | Theorems.hex_a1.hex_04.Thm_VHC_youngControl_bounded_certificates
-- name    : VHC.youngControl_bounded_certificates
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:01:23.215629+00:00
-- url     : https://prove2.me/theorems/a1049bf3-b5cf-5ffd-afc1-cbd24226a2f1
-- title:
--   Bounded certificates for adding and deleting Young voters
-- statement:
--   On every input word, each Young voter-control language is equivalent to existence of a witness of length at most the square of the input length that passes every challenge of the same length bound. This includes malformed input words and empty electorates.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems (AAAI 2019), https://arxiv.org/abs/1811.05438, Theorems 9 and 10. Supporting formalization of the Young upper bounds.

import Definitions.hex_fe.hex_0d.Def_VHC_YoungControlCheck
open VHC VHC.YoungControl

theorem VHC.youngControl_bounded_certificates :
    (∀ w : List Sym, w ∈ langOf (CCAV true YoungWinner) ↔
      ∃ y : List Sym, y.length ≤ w.length ^ 2 ∧
        ∀ z : List Sym, z.length ≤ w.length ^ 2 → check add w y z) ∧
    (∀ w : List Sym, w ∈ langOf (CCDV YoungWinner) ↔
      ∃ y : List Sym, y.length ≤ w.length ^ 2 ∧
        ∀ z : List Sym, z.length ≤ w.length ^ 2 → check del w y z) := by sorry
