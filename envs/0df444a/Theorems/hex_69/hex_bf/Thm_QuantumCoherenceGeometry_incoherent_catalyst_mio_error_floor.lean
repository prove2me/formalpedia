-- Prove2me | Theorems.hex_69.hex_bf.Thm_QuantumCoherenceGeometry_incoherent_catalyst_mio_error_floor
-- name    : QuantumCoherenceGeometry.incoherent_catalyst_mio_error_floor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:20:55.669459+00:00
-- url     : https://prove2.me/theorems/69bf4870-8c16-5a74-947c-a5ea5e93a344
-- title:
--   Incoherent catalyst mio error floor: Theorem 26 (Thm 6.1b): Exact cleared-denominator inequality behind the
-- statement:
--   Theorem 26 (Thm 6.1b): Exact cleared-denominator inequality behind the
--       k-independent incoherent-catalyst approximate-output floor:
--       from F_MIO(rho_q', m) <= F_MIO(rho, m) < F_MIO(tau, m) and
--       F_MIO(tau, m) - F_MIO(rho_q', m) <= (1/2)||rho_q' - tau||_1,
--       forces ||rho_q' - tau||_1 >= 2*(F_MIO(tau, m) - F_MIO(rho, m)) > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCoherenceGeometry.incoherent_catalyst_mio_error_floor` from `src/lean/QuantumCoherenceGeometry.lean` (`ARR-2026-4JA8XQYJN39N6VKB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Coherence Resource-Theory Geometry: Conference-Matrix MIO/DIO l1-Amplification Laws, Real-vs.-Complex Separations, 1-vs.-0 DIO/SIO Distillation Ga", AIRR.SCIENCE record ARR-2026-4JA8XQYJN39N6VKB, https://airr.science/papers/ARR-2026-4JA8XQYJN39N6VKB/ — src/lean/QuantumCoherenceGeometry.lean#L561-L569

theorem QuantumCoherenceGeometry.incoherent_catalyst_mio_error_floor (Frho Ftau Fout Dist : Int)
    (hmono : Fout ≤ Frho) (hlt : Frho < Ftau) (hvar : 2 * (Ftau - Fout) ≤ Dist) :
    2 * (Ftau - Frho) ≤ Dist ∧ 0 < Dist := by sorry
