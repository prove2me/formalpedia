-- Prove2me | Theorems.hex_98.hex_5e.Thm_KloostermanWignerMagic_qutrit_k1_cs_saturation
-- name    : KloostermanWignerMagic.qutrit_k1_cs_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:41:10.252369+00:00
-- url     : https://prove2.me/theorems/985eb22b-4ecd-516b-a303-c9f7ff17cc04
-- title:
--   Qutrit k1 cs saturation: Exact qutrit (d = 3, k = 1) saturation of the Cauchy-Schwarz bound:
-- statement:
--   Exact qutrit (d = 3, k = 1) saturation of the Cauchy-Schwarz bound:
--       (-1 + sqrt(1 * 2 * 8)) / 9 = (-1 + 4) / 9 = 1 / 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KloostermanWignerMagic.qutrit_k1_cs_saturation` from `lean/KloostermanWignerMagic.lean` (`ARR-2026-0EPZG2197D827BB3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kloosterman Magic States, Exact Discrete Wigner Negativity Bounds, and Affine Blocking-Set Obstructions in Odd Prime Dimensions", AIRR.SCIENCE record ARR-2026-0EPZG2197D827BB3, https://airr.science/papers/ARR-2026-0EPZG2197D827BB3/ — lean/KloostermanWignerMagic.lean#L145-L149

theorem KloostermanWignerMagic.qutrit_k1_cs_saturation :
    1 * (3 - 1) * (3 * 3 - 1) = 4 * 4 ∧ 3 * (4 - 1) = 3 * 3 := by sorry
