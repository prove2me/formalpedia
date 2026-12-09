-- Prove2me | Theorems.hex_84.hex_88.Thm_CartesianWedgeSNF_thm1_odd_cycle_square_identity
-- name    : CartesianWedgeSNF.thm1_odd_cycle_square_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:20:24.85192+00:00
-- url     : https://prove2.me/theorems/8488f959-8685-512a-9134-da5f71b32e77
-- title:
--   Thm1 odd cycle square identity: Theorem 1: Exact odd-cycle coprimality gcd(2h + 1, h*(h + 1)) = 1 via
-- statement:
--   Theorem 1: Exact odd-cycle coprimality gcd(2h + 1, h*(h + 1)) = 1 via
--       4*h*(h + 1) + 1 = (2h + 1)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianWedgeSNF.thm1_odd_cycle_square_identity` from `src/lean/CartesianWedgeSNFCore.lean` (`ARR-2026-0VV665Y7NH9J9VK6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Wedge-Sum Unimodular Congruence, Arrowhead Smith Normal Form, and Exact Pseudodeterminant Laws of Arbitrary d-Fold Cartesian Products G_1 [] G_2 [] ..", AIRR.SCIENCE record ARR-2026-0VV665Y7NH9J9VK6, https://airr.science/papers/ARR-2026-0VV665Y7NH9J9VK6/ â€” src/lean/CartesianWedgeSNFCore.lean#L13-L28

import Definitions.hex_34.hex_6b.Def_CartesianWedgeSNFCore_9J9VK6

open CartesianWedgeSNF

theorem CartesianWedgeSNF.thm1_odd_cycle_square_identity (h : Nat) :
    4 * (h * (h + 1)) + 1 = (2 * h + 1) * (2 * h + 1) := by sorry
