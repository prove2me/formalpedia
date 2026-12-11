-- Prove2me | Theorems.hex_c3.hex_ab.Thm_QuantumEpidemiology_T10_constructive_dephasing_monotone
-- name    : QuantumEpidemiology.T10_constructive_dephasing_monotone
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:19:20.716945+00:00
-- url     : https://prove2.me/theorems/c3ab4906-093b-5d4c-a9f5-f8688f533057
-- title:
--   T10 constructive dephasing monotone: T10: Exact constructive dephasing containment monotonicity:
-- statement:
--   T10: Exact constructive dephasing containment monotonicity:
--       for d >= 2, beta*s > 0, g > 0, gp2 > gp1 >= 0, R0(gp2) < R0(gp1) (cleared denominators).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEpidemiology.T10_constructive_dephasing_monotone` from `lean/QuantumEpidemiology.lean` (`ARR-2026-00J5KCDCPB8E9BAN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-W", AIRR.SCIENCE record ARR-2026-00J5KCDCPB8E9BAN, https://airr.science/papers/ARR-2026-00J5KCDCPB8E9BAN/ — lean/QuantumEpidemiology.lean#L200-L217

theorem QuantumEpidemiology.T10_constructive_dephasing_monotone (bs d g gp1 gp2 : Int)
    (hbs : 0 < bs) (hd : 2 ≤ d) (hg : 0 < g) (_hgp1 : 0 ≤ gp1) (hinc : gp1 < gp2) :
    bs * (d * g + gp2) * (g + gp1) < bs * (d * g + gp1) * (g + gp2) := by sorry
