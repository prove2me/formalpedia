-- Prove2me | Theorems.hex_82.hex_28.Thm_YM247_sympB_skew
-- name    : YM247.sympB_skew
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:17:52.892888+00:00
-- url     : https://prove2.me/theorems/8228e16c-ef5a-533b-b7d0-8833a897d551
-- title:
--   Symp B skew: Theorem 1c: Symplectic form antisymmetry u^T B v = -(v^T B u) and vanishing diagonal u^T B u = 0
-- statement:
--   Theorem 1c: Symplectic form antisymmetry u^T B v = -(v^T B u) and vanishing diagonal u^T B u = 0
--       for all integer vectors u, v in Z^4 (ensuring exact link antisymmetry A(x+r -> x) = -A(x -> x+r)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.sympB_skew` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L99-L112

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.sympB_skew (u v : Vec4) :
    sympB u v + sympB v u = 0 ∧ sympB u u = 0 := by sorry
