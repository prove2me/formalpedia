-- Prove2me | Theorems.hex_7a.hex_d1.Thm_QuantumIonChannels_T27_hopf_jacobian_determinant_identity
-- name    : QuantumIonChannels.T27_hopf_jacobian_determinant_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:12:39.441477+00:00
-- url     : https://prove2.me/theorems/7ad1121c-bc4c-542e-8923-f730bcfaa1a6
-- title:
--   T27 hopf jacobian determinant identity: T27: 2D Quantum FitzHugh–Nagumo Jacobian determinant identity on the Hopf locus Tr(J) = 0
-- statement:
--   T27: 2D Quantum FitzHugh–Nagumo Jacobian determinant identity on the Hopf locus Tr(J) = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumIonChannels.T27_hopf_jacobian_determinant_identity` from `lean/QuantumIonChannels.lean` (`ARR-2026-0XZ2Q78ANE90T85B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Neural Ion-Channel Gating and Excitability: Viète-Trisection Firing Thresholds, Dephasing-Triggered Action Potentials, and Global Bendix", AIRR.SCIENCE record ARR-2026-0XZ2Q78ANE90T85B, https://airr.science/papers/ARR-2026-0XZ2Q78ANE90T85B/ — lean/QuantumIonChannels.lean#L380-L384

theorem QuantumIonChannels.T27_hopf_jacobian_determinant_identity (S_minus_lam gK_gam tau : Int)
    (hHopf : tau * S_minus_lam = 1) :
    tau * (gK_gam - S_minus_lam) = tau * gK_gam - 1 := by sorry
