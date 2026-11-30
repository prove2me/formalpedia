-- Prove2me | Theorems.hex_80.hex_ff.Thm_Auto_aux_singlyCancellative_prismForm_expand
-- name    : Auto.aux_singlyCancellative_prismForm_expand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:09:03.913517+00:00
-- url     : https://prove2.me/theorems/80ffebb2-a37a-4346-8005-c6fa25d127d9
-- title:
--   Auto: aux singly Cancellative prism Form expand
-- statement:
--   Auxiliary Fubini expansion of the singly-cancellative prism form into the
--   individual unintegrated convolution summands.  This provides the common
--   product-measure expression to which the subsequent Cauchy--Schwarz argument
--   is applied.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3350-L3429
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3350-L3429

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

theorem Auto.aux_singlyCancellative_prismForm_expand
    (n k J : ℕ) (hJ : 1 ≤ J) (hk : 1 ≤ k) (hkn : k < n)
    (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    prismBrascampLiebForm n k hk hkn.le (singlyCancellativeKernel k J rho phi)
      (fun i x => F i x) =
      ∑ j, ∫ p : ((RealVector k × ℝ) × ℝ) × RealVector n,
        aux_singlyCancellativeExpandedKernel k (rho j) (phi j) p.1 *
          ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
            F (prismIndex hk hkn.le i)
              (aux_prismPullback n k hkn.le h i p.1.1.1 p.1.1.2 p.2) := by sorry
