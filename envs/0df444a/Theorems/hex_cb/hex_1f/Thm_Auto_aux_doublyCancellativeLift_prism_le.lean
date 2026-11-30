-- Prove2me | Theorems.hex_cb.hex_1f.Thm_Auto_aux_doublyCancellativeLift_prism_le
-- name    : Auto.aux_doublyCancellativeLift_prism_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:01:57.037417+00:00
-- url     : https://prove2.me/theorems/cb1f9efb-b5b7-57f6-a64d-b654a15f614e
-- title:
--   Auto: aux doubly Cancellative Lift prism le
-- statement:
--   Auxiliary for Proposition `Auto.doublyCauchySchwarzKernel_memW0`,
--    formalized as
--   `cauchySchwarzAtNMinusOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3215-L3259
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3215-L3259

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

theorem Auto.aux_doublyCancellativeLift_prism_le
    (n J : ℕ) (hn : 2 ≤ n) (rho rhotilde : Fin J → KKernel (n - 1))
    (phi : Fin J → ℝ → ℝ) (hrho : ∀ j, MemW0 (rho j))
    (hrhotilde : ∀ j, MemW0 (rhotilde j)) (hphi : ∀ j, MemW0 (phi j))
    (hle : ∀ j u, |rho j u| ≤ |rhotilde j u|)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    prismBrascampLiebForm n n (by omega) le_rfl
      (doublyCancellativeLift n J (by omega) rho phi) (fun i x => F i x) ≤
      prismBrascampLiebForm n n (by omega) le_rfl
        (doublyCancellativeLift n J (by omega) rhotilde phi) (fun i x => F i x) := by sorry
