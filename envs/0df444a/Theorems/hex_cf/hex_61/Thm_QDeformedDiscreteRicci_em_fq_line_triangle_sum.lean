-- Prove2me | Theorems.hex_cf.hex_61.Thm_QDeformedDiscreteRicci_em_fq_line_triangle_sum
-- name    : QDeformedDiscreteRicci.em_fq_line_triangle_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:05:36.898806+00:00
-- url     : https://prove2.me/theorems/cf61e7c1-0bdc-5fcd-81f6-b84e3da2517a
-- title:
--   Em fq line triangle sum: (21) Exact F_q-line + non-collinear triangle curvature budget identity (scaled by 2):
-- statement:
--   (21) Exact F_q-line + non-collinear triangle curvature budget identity (scaled by 2):
--       (q + 2) + (a_1 - (q - 2)) = 4 + a_1 = 2 * (2 + a_1 / 2) = alpha_MLSI lower bound!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QDeformedDiscreteRicci.em_fq_line_triangle_sum` from `lean/QDeformedDiscreteRicci.lean` (`ARR-2026-2FM5E5PEK29KRRG5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Bakry-Emery and Lin-Lu-Yau Curvatures, Erbar-Maas Entropic Lower Bounds, and the Lichnerowicz Chasm Across All Five q-Deformed Classical Association Schem", AIRR.SCIENCE record ARR-2026-2FM5E5PEK29KRRG5, https://airr.science/papers/ARR-2026-2FM5E5PEK29KRRG5/ â€” lean/QDeformedDiscreteRicci.lean#L410-L414

theorem QDeformedDiscreteRicci.em_fq_line_triangle_sum (q a1 : Int) :
    (q + 2) + (a1 - (q - 2)) = 4 + a1 := by sorry
