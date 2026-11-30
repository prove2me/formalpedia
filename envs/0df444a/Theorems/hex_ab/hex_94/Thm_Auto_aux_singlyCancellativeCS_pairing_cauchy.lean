-- Prove2me | Theorems.hex_ab.hex_94.Thm_Auto_aux_singlyCancellativeCS_pairing_cauchy
-- name    : Auto.aux_singlyCancellativeCS_pairing_cauchy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:39.975084+00:00
-- url     : https://prove2.me/theorems/ab940840-2bcf-4ebe-bfee-ac6dfe663271
-- title:
--   Auto: aux singly Cancellative CS pairing cauchy
-- statement:
--   The outer finite weighted Cauchy--Schwarz step in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  The hypotheses retain the
--   separate `A²` certificate so that `singlyCancellativeCauchySchwarz_bound`
--   can identify it with the lifted prism form.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4783-L4811
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4783-L4811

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

theorem Auto.aux_singlyCancellativeCS_pairing_cauchy
    (n k J : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hA : ∀ j, MemLp (fun p : aux_singlyCancellativeCSPairingSpace n k =>
      Real.sqrt |aux_singlyCancellativeCSRawR n k (rho j) p| *
        aux_singlyCancellativeCSRawA n k hk hkn.le (phi j) F p) 2 volume) :
    |∑ j, ∫ p : aux_singlyCancellativeCSPairingSpace n k,
      aux_singlyCancellativeCSRawR n k (rho j) p *
        aux_singlyCancellativeCSRawA n k hk hkn.le (phi j) F p *
          aux_singlyCancellativeCSRawB n k hk hkn.le F p| ^ 2 ≤
      (∑ j, ∫ p : aux_singlyCancellativeCSPairingSpace n k,
        |Real.sqrt |aux_singlyCancellativeCSRawR n k (rho j) p| *
          aux_singlyCancellativeCSRawA n k hk hkn.le (phi j) F p| ^ (2 : ℝ)) *
        (∑ j, ∫ p : aux_singlyCancellativeCSPairingSpace n k,
          |Real.sqrt |aux_singlyCancellativeCSRawR n k (rho j) p| *
            aux_singlyCancellativeCSRawB n k hk hkn.le F p| ^ (2 : ℝ)) := by sorry
