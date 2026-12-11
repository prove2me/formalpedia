-- Prove2me | Theorems.hex_a4.hex_10.Thm_QuantumMorphogenesis_T05_bloch_sphere_inward_drift_nonpos
-- name    : QuantumMorphogenesis.T05_bloch_sphere_inward_drift_nonpos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:15:36.519583+00:00
-- url     : https://prove2.me/theorems/a4108f83-dba9-56f8-9af4-58432a138faa
-- title:
--   T05 bloch sphere inward drift nonpos: T05: Bloch-sphere inward drift nonpositivity for gp >= 0, gz >= 0, z^2 <= 1, z0^2 <= 1
-- statement:
--   T05: Bloch-sphere inward drift nonpositivity for gp >= 0, gz >= 0, z^2 <= 1, z0^2 <= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMorphogenesis.T05_bloch_sphere_inward_drift_nonpos` from `lean/QuantumMorphogenesis.lean` (`ARR-2026-4ZTB1WN1HX9JST5G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Morphogenesis: Equal-Diffusion Lindblad-Turing Instability, Exact Reactivity-Dispersion Equivalence, and Bloch-Ball Pattern Formation", AIRR.SCIENCE record ARR-2026-4ZTB1WN1HX9JST5G, https://airr.science/papers/ARR-2026-4ZTB1WN1HX9JST5G/ — lean/QuantumMorphogenesis.lean#L83-L90

theorem QuantumMorphogenesis.T05_bloch_sphere_inward_drift_nonpos (z z0 gp gz : Int)
    (hgp : 0 ≤ gp) (hgz : 0 ≤ gz) (hz : z * z ≤ 1) (hz0 : z0 * z0 ≤ 1) :
    -(2 * gp * (1 - z * z)) - gz * ((z - z0) * (z - z0) + (1 - z0 * z0)) ≤ 0 := by sorry
