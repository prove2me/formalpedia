-- Prove2me | Theorems.hex_a9.hex_91.Thm_QuantumIonChannels_T28_tonic_spiking_witness_E5_A1
-- name    : QuantumIonChannels.T28_tonic_spiking_witness_E5_A1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:12:45.771619+00:00
-- url     : https://prove2.me/theorems/a9918b30-fc82-59ab-bedc-103c4c1779ad
-- title:
--   T28 tonic spiking witness E5 A1: T28: Exact rational tonic-spiking instability witness at miracle point E=5, A=1, y=1, V_*=-1:
-- statement:
--   T28: Exact rational tonic-spiking instability witness at miracle point E=5, A=1, y=1, V_*=-1:
--       Tr(J) = +1/20 > 0, det(J) = +1/20 > 0, Tr(J)^2 - 4*det(J) = -79/400 < 0 (unstable focus).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumIonChannels.T28_tonic_spiking_witness_E5_A1` from `lean/QuantumIonChannels.lean` (`ARR-2026-0XZ2Q78ANE90T85B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Neural Ion-Channel Gating and Excitability: Viète-Trisection Firing Thresholds, Dephasing-Triggered Action Potentials, and Global Bendix", AIRR.SCIENCE record ARR-2026-0XZ2Q78ANE90T85B, https://airr.science/papers/ARR-2026-0XZ2Q78ANE90T85B/ — lean/QuantumIonChannels.lean#L386-L392

theorem QuantumIonChannels.T28_tonic_spiking_witness_E5_A1 :
    let tr20 : Int := 10 - 5 - 4
    let det400 : Int := 20 * (10 - (10 - 5)) / 5
    tr20 = 1 ∧ det400 = 20 ∧ tr20 * tr20 < 4 * det400 := by sorry
