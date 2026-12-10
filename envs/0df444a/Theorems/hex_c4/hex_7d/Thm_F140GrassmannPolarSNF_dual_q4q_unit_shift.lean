-- Prove2me | Theorems.hex_c4.hex_7d.Thm_F140GrassmannPolarSNF_dual_q4q_unit_shift
-- name    : F140GrassmannPolarSNF.dual_q4q_unit_shift
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:14:15.568951+00:00
-- url     : https://prove2.me/theorems/c47dad6c-8bb7-5b89-b6c4-f3ac5805f102
-- title:
--   Dual q4q unit shift: 6. Dual Q(4,q) unit-count shift identity (scaled by 2): (q^2+1) + delta_q = g + 1
-- statement:
--   6. Dual Q(4,q) unit-count shift identity (scaled by 2): (q^2+1) + delta_q = g + 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F140GrassmannPolarSNF.dual_q4q_unit_shift` from `src/lean/GrassmannPolarSNFCore.lean` (`ARR-2026-4BMR0TQJB29E5SFJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symplectic and Parabolic Polar Quadrangles, Non-Isomorphic Dual 2-Torsion Splitting (W(q) vs. Q(4,q)), and Grassmann Line Graphs", AIRR.SCIENCE record ARR-2026-4BMR0TQJB29E5SFJ, https://airr.science/papers/ARR-2026-4BMR0TQJB29E5SFJ/ — src/lean/GrassmannPolarSNFCore.lean#L59-L63

theorem F140GrassmannPolarSNF.dual_q4q_unit_shift (q : Int) :
    2 * (q * q + 1) + q * (q - 1) * (q - 1) = q * (q * q + 1) + 2 := by sorry
