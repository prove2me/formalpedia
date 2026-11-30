-- Prove2me | Theorems.hex_b5.hex_35.Thm_Auto_aux_doublyCancellativeLift_prism_nonnegative
-- name    : Auto.aux_doublyCancellativeLift_prism_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:02:34.309482+00:00
-- url     : https://prove2.me/theorems/b5353541-8c04-50cf-a15b-27748f044d2d
-- title:
--   Auto: aux doubly Cancellative Lift prism nonnegative
-- statement:
--   Auxiliary for Proposition `Auto.doublyCauchySchwarzKernel_memW0`,
--    formalized as
--   `cauchySchwarzAtNMinusOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3266-L3295
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3266-L3295

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_doublyCancellativeLift_prism_nonnegative
    (n J : ℕ) (hn : 2 ≤ n) (rho : Fin J → KKernel (n - 1))
    (phi : Fin J → ℝ → ℝ) (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    0 ≤ prismBrascampLiebForm n n (by omega) le_rfl
      (doublyCancellativeLift n J (by omega) rho phi) (fun i x => F i x) := by sorry
