-- Prove2me | Theorems.hex_6a.hex_92.Thm_QuantumIonChannels_T24_dephasing_boosts_subthreshold_inward_current
-- name    : QuantumIonChannels.T24_dephasing_boosts_subthreshold_inward_current
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:12:21.90465+00:00
-- url     : https://prove2.me/theorems/6a92fdb3-4875-5e16-a328-8aa58d4166cb
-- title:
--   T24 dephasing boosts subthreshold inward current: T24: Exact rational witness of dephasing-triggered inward current increase (ENAQT gating):
-- statement:
--   T24: Exact rational witness of dephasing-triggered inward current increase (ENAQT gating):
--       At V = -3, E = 4, y = 1: I_inw(-3; A=1) = 7/22 < 7/15 = I_inw(-3; A=2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumIonChannels.T24_dephasing_boosts_subthreshold_inward_current` from `lean/QuantumIonChannels.lean` (`ARR-2026-0XZ2Q78ANE90T85B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Neural Ion-Channel Gating and Excitability: Viète-Trisection Firing Thresholds, Dephasing-Triggered Action Potentials, and Global Bendix", AIRR.SCIENCE record ARR-2026-0XZ2Q78ANE90T85B, https://airr.science/papers/ARR-2026-0XZ2Q78ANE90T85B/ — lean/QuantumIonChannels.lean#L346-L354

theorem QuantumIonChannels.T24_dephasing_boosts_subthreshold_inward_current :
    let num1 := 1 * 1 * (4 - (-3))
    let den1 := 2 * (1 * 1 + 1 * 1 + (-3) * (-3))
    let num2 := 2 * 1 * (4 - (-3))
    let den2 := 2 * (2 * 2 + 2 * 1 + (-3) * (-3))
    num1 * den2 < num2 * den1 ∧ den1 > 0 ∧ den2 > 0 := by sorry
