-- Prove2me | Theorems.hex_aa.hex_bd.Thm_QDeformedDiscreteRicci_dbip_alt_pos
-- name    : QDeformedDiscreteRicci.dbip_alt_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:07:24.15955+00:00
-- url     : https://prove2.me/theorems/aabd35bf-ee94-54b8-b581-0617b4b40260
-- title:
--   Dbip alt pos: (20) Alternating Forms Alt_q(n) Class-2 bipartite degree:
-- statement:
--   (20) Alternating Forms Alt_q(n) Class-2 bipartite degree:
--       d_bip(Alt) = q^4 - q^3 + q = q * (q^2*(q - 1) + 1) >= 10 for all q >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QDeformedDiscreteRicci.dbip_alt_pos` from `lean/QDeformedDiscreteRicci.lean` (`ARR-2026-2FM5E5PEK29KRRG5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Bakry-Emery and Lin-Lu-Yau Curvatures, Erbar-Maas Entropic Lower Bounds, and the Lichnerowicz Chasm Across All Five q-Deformed Classical Association Schem", AIRR.SCIENCE record ARR-2026-2FM5E5PEK29KRRG5, https://airr.science/papers/ARR-2026-2FM5E5PEK29KRRG5/ â€” lean/QDeformedDiscreteRicci.lean#L390-L404

theorem QDeformedDiscreteRicci.dbip_alt_pos (q : Int) (hq : 2 ≤ q) :
    10 ≤ q * (q * q * (q - 1) + 1) := by sorry
