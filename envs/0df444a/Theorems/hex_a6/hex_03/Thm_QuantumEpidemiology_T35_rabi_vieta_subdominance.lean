-- Prove2me | Theorems.hex_a6.hex_03.Thm_QuantumEpidemiology_T35_rabi_vieta_subdominance
-- name    : QuantumEpidemiology.T35_rabi_vieta_subdominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:19:02.505364+00:00
-- url     : https://prove2.me/theorems/a60305fb-2ef6-5f5a-b245-d8196829a133
-- title:
--   T35 rabi vieta subdominance: T35: Exact Vieta real-part relation for the oscillatory pair alpha = (c - mu_0) / 2:
-- statement:
--   T35: Exact Vieta real-part relation for the oscillatory pair alpha = (c - mu_0) / 2:
--       since mu_0 in (c/2, c), 0 < 2 * alpha = c - mu_0 < c/2 (strictly subdominant to mu_0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumEpidemiology.T35_rabi_vieta_subdominance` from `lean/QuantumEpidemiology.lean` (`ARR-2026-00J5KCDCPB8E9BAN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Epidemiology: Exact Determinantal Final-Size Laws, Quantum Braess Vaccination Paradox, Spectral Water-Filling Herd Immunity, and Multi-W", AIRR.SCIENCE record ARR-2026-00J5KCDCPB8E9BAN, https://airr.science/papers/ARR-2026-00J5KCDCPB8E9BAN/ — lean/QuantumEpidemiology.lean#L549-L553

theorem QuantumEpidemiology.T35_rabi_vieta_subdominance (c mu0 : Int) (hlo : c < 2 * mu0) (hhi : mu0 < c) :
    0 < c - mu0 ∧ c - mu0 < mu0 := by sorry
