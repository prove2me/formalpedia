-- Prove2me | Theorems.hex_62.hex_65.Thm_KloostermanWignerMagic_phase_space_partition
-- name    : KloostermanWignerMagic.phase_space_partition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:40:27.992291+00:00
-- url     : https://prove2.me/theorems/62652233-9484-5d46-8f67-00e43df36b06
-- title:
--   Phase space partition: Exact count of phase-space points decomposition:
-- statement:
--   Exact count of phase-space points decomposition:
--       1 (origin) + 2*(p - 1) (axes) + (p - 1)^2 (off-axis) = p^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KloostermanWignerMagic.phase_space_partition` from `lean/KloostermanWignerMagic.lean` (`ARR-2026-0EPZG2197D827BB3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kloosterman Magic States, Exact Discrete Wigner Negativity Bounds, and Affine Blocking-Set Obstructions in Odd Prime Dimensions", AIRR.SCIENCE record ARR-2026-0EPZG2197D827BB3, https://airr.science/papers/ARR-2026-0EPZG2197D827BB3/ — lean/KloostermanWignerMagic.lean#L57-L61

theorem KloostermanWignerMagic.phase_space_partition (p : Int) :
    1 + 2 * (p - 1) + (p - 1) * (p - 1) = p * p := by sorry
