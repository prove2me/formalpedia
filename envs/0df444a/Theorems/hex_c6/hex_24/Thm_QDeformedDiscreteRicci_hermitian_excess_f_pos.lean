-- Prove2me | Theorems.hex_c6.hex_24.Thm_QDeformedDiscreteRicci_hermitian_excess_f_pos
-- name    : QDeformedDiscreteRicci.hermitian_excess_f_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:07:17.892321+00:00
-- url     : https://prove2.me/theorems/c624e4d8-d046-5332-ab59-54e0fc658d82
-- title:
--   Hermitian excess f pos: (15) Hermitian Forms Her_{q^2}(n) V_f excess K*(q - 2)*(q + 1) + 2 > 0 for q >= 2, K >= 2
-- statement:
--   (15) Hermitian Forms Her_{q^2}(n) V_f excess K*(q - 2)*(q + 1) + 2 > 0 for q >= 2, K >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QDeformedDiscreteRicci.hermitian_excess_f_pos` from `lean/QDeformedDiscreteRicci.lean` (`ARR-2026-2FM5E5PEK29KRRG5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Bakry-Emery and Lin-Lu-Yau Curvatures, Erbar-Maas Entropic Lower Bounds, and the Lichnerowicz Chasm Across All Five q-Deformed Classical Association Schem", AIRR.SCIENCE record ARR-2026-2FM5E5PEK29KRRG5, https://airr.science/papers/ARR-2026-2FM5E5PEK29KRRG5/ â€” lean/QDeformedDiscreteRicci.lean#L305-L309

theorem QDeformedDiscreteRicci.hermitian_excess_f_pos (q K : Int) (hq : 2 ≤ q) (hK : 2 ≤ K) :
    0 < K * (q - 2) * (q + 1) + 2 := by sorry
