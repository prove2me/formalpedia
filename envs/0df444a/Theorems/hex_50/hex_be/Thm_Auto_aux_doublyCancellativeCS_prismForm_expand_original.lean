-- Prove2me | Theorems.hex_50.hex_be.Thm_Auto_aux_doublyCancellativeCS_prismForm_expand_original
-- name    : Auto.aux_doublyCancellativeCS_prismForm_expand_original
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:31:26.492239+00:00
-- url     : https://prove2.me/theorems/50beefd1-b007-5b55-8b01-9400a296c829
-- title:
--   Auto: aux doubly Cancellative CS prism Form expand original
-- statement:
--   Auxiliary expansion of the top-dimensional doubly-cancellative prism form
--   into integrals of the original-coordinate raw integrand. It isolates the
--   finite-sum/Fubini rearrangement needed to reach the two Cauchy--Schwarz
--   brackets.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8711-L8807
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8711-L8807

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_doublyCancellativeCS_prismForm_expand_original
    (k J : ℕ) (rho : Fin J → KKernel (k + 1))
    (phi : Fin J → ℝ → ℝ) (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j))
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    prismBrascampLiebForm (k + 1 + 1) (k + 1) (by omega) (by omega)
      (doublyCancellativeKernel (k + 1 + 1) J rho phi) (fun i x => F i x) =
      ∑ j, ∫ p : aux_doublyCancellativeCSOriginalSpace (k + 1 + 1) (k + 1),
        aux_doublyCancellativeCSOriginalIntegrand (k + 1 + 1) (k + 1)
          (by omega) (by omega) (rho j) (phi j) F p := by sorry
