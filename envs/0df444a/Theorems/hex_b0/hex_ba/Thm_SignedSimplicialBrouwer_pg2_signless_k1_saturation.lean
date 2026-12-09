-- Prove2me | Theorems.hex_b0.hex_ba.Thm_SignedSimplicialBrouwer_pg2_signless_k1_saturation
-- name    : SignedSimplicialBrouwer.pg2_signless_k1_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:55:18.586271+00:00
-- url     : https://prove2.me/theorems/b0ba6416-5789-5003-9749-41b2a5800b40
-- title:
--   Pg2 signless k1 saturation: Exact signless projective plane PG(2, q) saturation of lambda_1 = m + r:
-- statement:
--   Exact signless projective plane PG(2, q) saturation of lambda_1 = m + r:
--       (q + 1)^2 = (q^2 + q + 1) + q.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedSimplicialBrouwer.pg2_signless_k1_saturation` from `lean/SignedSimplicialBrouwer.lean` (`ARR-2026-3W51NF37VT99BBXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Higher-Dimensional Signed and Hermitian Simplicial Brouwer Chasm: Universal Ridge-Degree-2 Realization, Bush-Hadamard Blowups, and Linear-Hypergraph Spectra", AIRR.SCIENCE record ARR-2026-3W51NF37VT99BBXD, https://airr.science/papers/ARR-2026-3W51NF37VT99BBXD/ â€” lean/SignedSimplicialBrouwer.lean#L173-L177

theorem SignedSimplicialBrouwer.pg2_signless_k1_saturation (q : Int) :
    (q + 1) * (q + 1) = (q * q + q + 1) + q := by sorry
