-- Prove2me | Theorems.hex_9d.hex_2c.Thm_TransitiveTournamentPGST_universal_gap_lt_two_over_n
-- name    : TransitiveTournamentPGST.universal_gap_lt_two_over_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:18:55.308636+00:00
-- url     : https://prove2.me/theorems/9d2c5600-c69d-53c3-b16d-8f66e6753eb6
-- title:
--   Universal gap lt two over n: Theorem 4.1(a) sign-comparison bound: for every odd prime q >= 3 and rational
-- statement:
--   Theorem 4.1(a) sign-comparison bound: for every odd prime q >= 3 and rational
--       delta_q = a / b <= 1/2 (i.e. 2*a <= b), the Euler-obstruction gap 16*delta_q^2 / (n*q*(q+3))
--       is strictly smaller than 2/n (ensuring the odd-n opposite-sign case never weakens the bound).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TransitiveTournamentPGST.universal_gap_lt_two_over_n` from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L402-L430

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.universal_gap_lt_two_over_n (q a b : Nat) (hq : q ≥ 3) (hb : b ≥ 1) (hdelta : 2 * a ≤ b) :
    16 * a * a < 2 * b * b * q * (q + 3) := by sorry
