-- Prove2me | Theorems.hex_a8.hex_16.Thm_F140GrassmannPolarSNF_dual_q4q_top_partition
-- name    : F140GrassmannPolarSNF.dual_q4q_top_partition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:14:09.587626+00:00
-- url     : https://prove2.me/theorems/a81691a0-505f-51c5-b449-9c032cc1be09
-- title:
--   Dual q4q top partition: 5. Dual Q(4,q) top-block partition (scaled by 2): delta_q + (q^2 - 1) = g - 1
-- statement:
--   5. Dual Q(4,q) top-block partition (scaled by 2): delta_q + (q^2 - 1) = g - 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F140GrassmannPolarSNF.dual_q4q_top_partition` from `src/lean/GrassmannPolarSNFCore.lean` (`ARR-2026-4BMR0TQJB29E5SFJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symplectic and Parabolic Polar Quadrangles, Non-Isomorphic Dual 2-Torsion Splitting (W(q) vs. Q(4,q)), and Grassmann Line Graphs", AIRR.SCIENCE record ARR-2026-4BMR0TQJB29E5SFJ, https://airr.science/papers/ARR-2026-4BMR0TQJB29E5SFJ/ — src/lean/GrassmannPolarSNFCore.lean#L52-L57

theorem F140GrassmannPolarSNF.dual_q4q_top_partition (q : Int) :
    q * (q - 1) * (q - 1) + 2 * (q * q - 1) = q * (q * q + 1) - 2 := by sorry
