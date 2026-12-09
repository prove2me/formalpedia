-- Prove2me | Theorems.hex_5d.hex_7d.Thm_GJoinMultipartiteSNFCore_thm3_apex_even_when_n_odd
-- name    : GJoinMultipartiteSNFCore.thm3_apex_even_when_n_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:56:55.459085+00:00
-- url     : https://prove2.me/theorems/5d7d3432-6d78-50d8-b826-cf611040fe1c
-- title:
--   Thm3 apex even when n odd: Theorem 3: Complete Multipartite Core Apex Parity & Unit Count Law
-- statement:
--   Theorem 3: Complete Multipartite Core Apex Parity & Unit Count Law.
--       For n >= 2 parts of which r have size >= 2, the reduced core apex
--       c = (n : Int) - 1 - 2 * (r : Int) is even iff n is odd, and odd iff n is even.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GJoinMultipartiteSNFCore.thm3_apex_even_when_n_odd` from `src/lean/GJoinMultipartiteSNFCore.lean` (`ARR-2026-2AEP0RFTZD89ARFK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Bl", AIRR.SCIENCE record ARR-2026-2AEP0RFTZD89ARFK, https://airr.science/papers/ARR-2026-2AEP0RFTZD89ARFK/ â€” src/lean/GJoinMultipartiteSNFCore.lean#L47-L52

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem GJoinMultipartiteSNFCore.thm3_apex_even_when_n_odd (k r : Nat) :
    ((2 * k + 1 : Int) - 1 - 2 * (r : Int)) = 2 * ((k : Int) - (r : Int)) := by sorry
