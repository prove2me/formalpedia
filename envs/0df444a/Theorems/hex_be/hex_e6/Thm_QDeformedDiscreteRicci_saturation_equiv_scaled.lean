-- Prove2me | Theorems.hex_be.hex_e6.Thm_QDeformedDiscreteRicci_saturation_equiv_scaled
-- name    : QDeformedDiscreteRicci.saturation_equiv_scaled
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:05:13.644832+00:00
-- url     : https://prove2.me/theorems/bee6150c-c2ff-59b4-b54f-69fd4489a9ca
-- title:
--   Saturation equiv scaled: (3) Equivalence of Bakry-Emery saturation on 1^perp:
-- statement:
--   (3) Equivalence of Bakry-Emery saturation on 1^perp:
--       (2k + a_1) - 4*e_A1 - 4*e_BBT/c_2 >= 4 + a_1
--       <=> 2*c_2*e_A1 + 2*e_BBT <= c_2*(k - 2) (scaled by 2*c_2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QDeformedDiscreteRicci.saturation_equiv_scaled` from `lean/QDeformedDiscreteRicci.lean` (`ARR-2026-2FM5E5PEK29KRRG5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Bakry-Emery and Lin-Lu-Yau Curvatures, Erbar-Maas Entropic Lower Bounds, and the Lichnerowicz Chasm Across All Five q-Deformed Classical Association Schem", AIRR.SCIENCE record ARR-2026-2FM5E5PEK29KRRG5, https://airr.science/papers/ARR-2026-2FM5E5PEK29KRRG5/ â€” lean/QDeformedDiscreteRicci.lean#L90-L108

theorem QDeformedDiscreteRicci.saturation_equiv_scaled (k a1 c2 eA1 eBBT : Int) :
    c2 * (2 * k + a1) - 4 * c2 * eA1 - 4 * eBBT - c2 * (4 + a1)
      = 2 * (c2 * (k - 2) - (2 * c2 * eA1 + 2 * eBBT)) := by sorry
