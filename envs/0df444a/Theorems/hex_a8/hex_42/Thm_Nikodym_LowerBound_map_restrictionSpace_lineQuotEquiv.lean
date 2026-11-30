-- Prove2me | Theorems.hex_a8.hex_42.Thm_Nikodym_LowerBound_map_restrictionSpace_lineQuotEquiv
-- name    : Nikodym.LowerBound.map_restrictionSpace_lineQuotEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:45:54.989053+00:00
-- url     : https://prove2.me/theorems/a8426190-dacf-52a7-b3e5-397f242eb22d
-- title:
--   Lower Bound: map restriction Space line Quot Equiv
-- statement:
--   Blueprint F04: the isomorphism `P_d ⧸ λ_{b,v} ≃ K[T]` carries `V_{λ_{b,v}}(t)` onto
--   `K[T]_{<t+1}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L203-L209
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L203-L209

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem Nikodym.LowerBound.map_restrictionSpace_lineQuotEquiv {v : Fin d → K} (hv : v ≠ 0) (t : ℕ) :
    (restrictionSpace (lineIdeal b v) t).map
        ((lineQuotEquiv b hv).toLinearEquiv : MvPolynomial (Fin d) K ⧸ lineIdeal b v →ₗ[K]
          Polynomial K) =
      Polynomial.degreeLT K (t + 1) := by sorry
