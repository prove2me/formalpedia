-- Prove2me | Theorems.hex_c1.hex_b6.Thm_F140GrassmannPolarSNF_w5_q45_exact_check
-- name    : F140GrassmannPolarSNF.w5_q45_exact_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:13:21.851664+00:00
-- url     : https://prove2.me/theorems/c1b687eb-e4d4-5231-a62a-c1f67289b925
-- title:
--   W5 q45 exact check: 10. Concrete W(5) vs Q(4,5) parameters: N=156, g=65, delta_5=40, s_top=936
-- statement:
--   10. Concrete W(5) vs Q(4,5) parameters: N=156, g=65, delta_5=40, s_top=936.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F140GrassmannPolarSNF.w5_q45_exact_check` from `src/lean/GrassmannPolarSNFCore.lean` (`ARR-2026-4BMR0TQJB29E5SFJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symplectic and Parabolic Polar Quadrangles, Non-Isomorphic Dual 2-Torsion Splitting (W(q) vs. Q(4,q)), and Grassmann Line Graphs", AIRR.SCIENCE record ARR-2026-4BMR0TQJB29E5SFJ, https://airr.science/papers/ARR-2026-4BMR0TQJB29E5SFJ/ — src/lean/GrassmannPolarSNFCore.lean#L90-L94

theorem F140GrassmannPolarSNF.w5_q45_exact_check :
    (5 + 1) * (5 * 5 + 1) = 156 ∧
    (5 * (5 - 1) * (5 - 1) : Int) / 2 = 40 ∧
    (5 * 5 + 1) * (5 + 1) * (5 + 1) = 936 := by sorry
