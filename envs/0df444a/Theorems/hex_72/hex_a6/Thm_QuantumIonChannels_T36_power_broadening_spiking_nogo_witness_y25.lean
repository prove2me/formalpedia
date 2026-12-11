-- Prove2me | Theorems.hex_72.hex_a6.Thm_QuantumIonChannels_T36_power_broadening_spiking_nogo_witness_y25
-- name    : QuantumIonChannels.T36_power_broadening_spiking_nogo_witness_y25
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:13:22.507248+00:00
-- url     : https://prove2.me/theorems/72a696ea-2691-5ce7-b047-49cfa1fe2945
-- title:
--   T36 power broadening spiking nogo witness y25: T36: Power-broadening self-quenching of tonic spiking at ZERO pure dephasing (A = 1, y = 25, E = 5):
-- statement:
--   T36: Power-broadening self-quenching of tonic spiking at ZERO pure dephasing (A = 1, y = 25, E = 5):
--       Over-driving coherent tunneling kills neural tonic spiking globally via Bendixson–Dulac!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumIonChannels.T36_power_broadening_spiking_nogo_witness_y25` from `lean/QuantumIonChannels.lean` (`ARR-2026-0XZ2Q78ANE90T85B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Neural Ion-Channel Gating and Excitability: Viète-Trisection Firing Thresholds, Dephasing-Triggered Action Potentials, and Global Bendix", AIRR.SCIENCE record ARR-2026-0XZ2Q78ANE90T85B, https://airr.science/papers/ARR-2026-0XZ2Q78ANE90T85B/ — lean/QuantumIonChannels.lean#L482-L487

theorem QuantumIonChannels.T36_power_broadening_spiking_nogo_witness_y25 :
    27 * (25 * 25) * (1 * 1 + 1 * 25 + 5 * 5) * (20 * 20)
    < 256 * 1 * ((1 + 25) * (1 + 25) * (1 + 25)) * (9 * 9) := by sorry
