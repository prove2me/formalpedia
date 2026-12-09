-- Prove2me | Theorems.hex_57.hex_67.Thm_QDeformedDiscreteRicci_alt_excess_v1_pos
-- name    : QDeformedDiscreteRicci.alt_excess_v1_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:06:42.675298+00:00
-- url     : https://prove2.me/theorems/57674e75-6528-523b-a20f-3f68d84fc767
-- title:
--   Alt excess v1 pos: (16) Alternating Forms Alt_q(n) V_1 excess (Q*q + 1)*(Q*q^2 - 1) > 0 for q >= 2, Q >= 4
-- statement:
--   (16) Alternating Forms Alt_q(n) V_1 excess (Q*q + 1)*(Q*q^2 - 1) > 0 for q >= 2, Q >= 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QDeformedDiscreteRicci.alt_excess_v1_pos` from `lean/QDeformedDiscreteRicci.lean` (`ARR-2026-2FM5E5PEK29KRRG5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Bakry-Emery and Lin-Lu-Yau Curvatures, Erbar-Maas Entropic Lower Bounds, and the Lichnerowicz Chasm Across All Five q-Deformed Classical Association Schem", AIRR.SCIENCE record ARR-2026-2FM5E5PEK29KRRG5, https://airr.science/papers/ARR-2026-2FM5E5PEK29KRRG5/ â€” lean/QDeformedDiscreteRicci.lean#L311-L325

theorem QDeformedDiscreteRicci.alt_excess_v1_pos (q Q : Int) (hq : 2 ≤ q) (hQ : 4 ≤ Q) :
    0 < (Q * q + 1) * (Q * (q * q) - 1) := by sorry
