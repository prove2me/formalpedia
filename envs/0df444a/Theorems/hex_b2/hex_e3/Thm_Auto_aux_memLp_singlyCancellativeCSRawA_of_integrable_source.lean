-- Prove2me | Theorems.hex_b2.hex_e3.Thm_Auto_aux_memLp_singlyCancellativeCSRawA_of_integrable_source
-- name    : Auto.aux_memLp_singlyCancellativeCSRawA_of_integrable_source
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:23:19.862477+00:00
-- url     : https://prove2.me/theorems/b2e35c4c-fe72-5221-92d7-f4e63c4fb344
-- title:
--   Auto: aux mem Lp singly Cancellative CSRaw A of integrable source
-- statement:
--   Auxiliary `L²` certificate for the A-factor in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  Given the absolute-integrability
--   certificate for the grouped source square, it is used by
--   `aux_memLp_singlyCancellativeCSRawA` in the proof of
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5925-L5972
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5925-L5972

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

theorem Auto.aux_memLp_singlyCancellativeCSRawA_of_integrable_source
    (k d : ℕ) (hk : 1 ≤ k) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ)
    (hsource : Integrable (fun s : aux_singlyCancellativeA2GroupedSource k d =>
      aux_singlyCancellativeA2SourceKernelFactor k d rho phi s *
        aux_singlyCancellativeA2SourceCornerProduct k d hk (fun i x => F i x) s)) :
    MemLp (fun p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k =>
      Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k rho p| *
        aux_singlyCancellativeCSRawA (k + 1 + d) k hk (by omega) phi F p) 2 volume := by sorry
