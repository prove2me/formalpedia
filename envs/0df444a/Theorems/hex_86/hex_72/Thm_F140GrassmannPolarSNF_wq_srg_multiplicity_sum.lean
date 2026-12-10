-- Prove2me | Theorems.hex_86.hex_72.Thm_F140GrassmannPolarSNF_wq_srg_multiplicity_sum
-- name    : F140GrassmannPolarSNF.wq_srg_multiplicity_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:12:45.933542+00:00
-- url     : https://prove2.me/theorems/86721ec1-25df-540e-92b0-631dab91d7b2
-- title:
--   Wq srg multiplicity sum: 1. W(q) vertex count N = (q+1)(q^2+1) = f + g + 1 (scaled by 2)
-- statement:
--   1. W(q) vertex count N = (q+1)(q^2+1) = f + g + 1 (scaled by 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F140GrassmannPolarSNF.wq_srg_multiplicity_sum` from `src/lean/GrassmannPolarSNFCore.lean` (`ARR-2026-4BMR0TQJB29E5SFJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symplectic and Parabolic Polar Quadrangles, Non-Isomorphic Dual 2-Torsion Splitting (W(q) vs. Q(4,q)), and Grassmann Line Graphs", AIRR.SCIENCE record ARR-2026-4BMR0TQJB29E5SFJ, https://airr.science/papers/ARR-2026-4BMR0TQJB29E5SFJ/ — src/lean/GrassmannPolarSNFCore.lean#L11-L23

theorem F140GrassmannPolarSNF.wq_srg_multiplicity_sum (q : Int) :
    q * (q + 1) * (q + 1) + q * (q * q + 1) + 2 = 2 * ((q + 1) * (q * q + 1)) := by sorry
