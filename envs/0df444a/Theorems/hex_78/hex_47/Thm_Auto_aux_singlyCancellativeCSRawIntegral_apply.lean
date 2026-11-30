-- Prove2me | Theorems.hex_78.hex_47.Thm_Auto_aux_singlyCancellativeCSRawIntegral_apply
-- name    : Auto.aux_singlyCancellativeCSRawIntegral_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:33.503739+00:00
-- url     : https://prove2.me/theorems/7847d8c0-d687-5e1f-b4ed-8efccbccc347
-- title:
--   Auto: aux singly Cancellative CSRaw Integral apply
-- statement:
--   The scalar fibre integral of the raw Fubini integrand is the product of the
--   outer `R`, `A`, and `B` factors in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  It is used by
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4015-L4029
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4015-L4029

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

theorem Auto.aux_singlyCancellativeCSRawIntegral_apply (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (p : aux_singlyCancellativeCSPairingSpace n k) :
    (∫ r : ℝ, aux_singlyCancellativeCSFubiniIntegrand n k hk hkn rho phi F (p, r)) =
      aux_singlyCancellativeCSRawR n k rho p *
        aux_singlyCancellativeCSRawA n k hk hkn phi F p *
          aux_singlyCancellativeCSRawB n k hk hkn F p := by sorry
