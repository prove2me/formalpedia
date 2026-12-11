-- Prove2me | Theorems.hex_5f.hex_05.Thm_UnitaryMultFiniteFree_thm16_n3_deltoid_det_nonneg
-- name    : UnitaryMultFiniteFree.thm16_n3_deltoid_det_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:12:05.680322+00:00
-- url     : https://prove2.me/theorems/5f05a18a-f347-54b3-8f83-8f0be2716264
-- title:
--   Thm16 n3 deltoid det nonneg (ARR-2026-58BTC6TXED819AXF)
-- statement:
--   Formalized theorem `UnitaryMultFiniteFree.thm16_n3_deltoid_det_nonneg` from **Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, and Unitary Stam for n in {2, 3, 4}** (`ARR-2026-58BTC6TXED819AXF`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/UnitaryMultiplicativeFiniteFree.lean` (`ARR-2026-58BTC6TXED819AXF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, an", AIRR.SCIENCE record ARR-2026-58BTC6TXED819AXF, https://airr.science/papers/ARR-2026-58BTC6TXED819AXF/ — lean/UnitaryMultiplicativeFiniteFree.lean#L335-L350

theorem UnitaryMultFiniteFree.thm16_n3_deltoid_det_nonneg (dA dB MA MB : Int)
    (hA : 4 * MA ≤ dA) (hB : 4 * MB ≤ dB) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB) :
    36 * (MA * MB) ≤ 9 * (dA * dB) := by sorry
