-- Prove2me | Theorems.hex_59.hex_17.Thm_SignlessLaplacianCore_four_dvd_of_odd_left
-- name    : SignlessLaplacianCore.four_dvd_of_odd_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:16:18.431586+00:00
-- url     : https://prove2.me/theorems/59173a18-e42e-5549-90f0-8f7d8d19c5d0
-- title:
--   Four dvd of odd left: 1. Universal 2-adic signless obstruction: if 4 | a * b and a is odd, then 4 | b
-- statement:
--   1. Universal 2-adic signless obstruction: if 4 | a * b and a is odd, then 4 | b.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignlessLaplacianCore.four_dvd_of_odd_left` from `src/lean/SignlessLaplacianSNFCore.lean` (`ARR-2026-60W7YYZ3FY99986R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Signless Laplacian Smith Normal Forms: Unoriented Incidence 2-Adic Obstruction, Complete Multipartite and Uniform Turan Laws, Exact Fibonacci Wheel SN", AIRR.SCIENCE record ARR-2026-60W7YYZ3FY99986R, https://airr.science/papers/ARR-2026-60W7YYZ3FY99986R/ â€” src/lean/SignlessLaplacianSNFCore.lean#L15-L27

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem SignlessLaplacianCore.four_dvd_of_odd_left (a b : Nat) (hodd : a % 2 = 1) (h4 : 4 ∣ a * b) :
    4 ∣ b := by sorry
