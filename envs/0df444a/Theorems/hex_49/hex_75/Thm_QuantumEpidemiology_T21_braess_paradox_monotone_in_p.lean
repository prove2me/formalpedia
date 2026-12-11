-- Prove2me | Theorems.hex_49.hex_75.Thm_QuantumEpidemiology_T21_braess_paradox_monotone_in_p
-- name    : QuantumEpidemiology.T21_braess_paradox_monotone_in_p
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:19:44.669868+00:00
-- url     : https://prove2.me/theorems/49759344-8af2-5020-a2da-5f83a638afa6
-- title:
--   T21 braess paradox monotone in p: T21: Quantum Braess Vaccination Paradox exact rational formula (beta=16, gamma=1, s=1):
-- statement:
--   T21: Quantum Braess Vaccination Paradox exact rational formula (beta=16, gamma=1, s=1):
--       With q = sqrt(1 - p) in [0, 1], R0_Q(p) = 4 * (1 - q)^2.
--       Strict monotonicity: 0 <= q2 < q1 <= 1 => R0(q1) < R0(q2) (more vaccination = HIGHER R0!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEpidemiology.T21_braess_paradox_monotone_in_p` from `lean/QuantumEpidemiology.lean` (`ARR-2026-00J5KCDCPB8E9BAN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-W", AIRR.SCIENCE record ARR-2026-00J5KCDCPB8E9BAN, https://airr.science/papers/ARR-2026-00J5KCDCPB8E9BAN/ — lean/QuantumEpidemiology.lean#L347-L362

theorem QuantumEpidemiology.T21_braess_paradox_monotone_in_p (q1 q2 D : Int)
    (_hD : 0 < D) (_hq2 : 0 ≤ q2) (hlt : q2 < q1) (hq1 : q1 ≤ D) :
    4 * (D - q1) * (D - q1) < 4 * (D - q2) * (D - q2) := by sorry
