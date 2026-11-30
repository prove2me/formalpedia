-- Prove2me | Theorems.hex_72.hex_52.Thm_Auto_aux_singlyCancellativeA2_weightedSquare_eq_source
-- name    : Auto.aux_singlyCancellativeA2_weightedSquare_eq_source
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:41.675748+00:00
-- url     : https://prove2.me/theorems/72523377-ef9e-4ead-bdd2-5b00212b37f8
-- title:
--   Auto: aux singly Cancellative A2 weighted Square eq source
-- statement:
--   Auxiliary Fubini identity for the A² term in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  It is used by
--   `singlyCancellativeCauchySchwarz_bound` to replace the weighted raw A-square
--   by the grouped source integral.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6656-L6752
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6656-L6752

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

theorem Auto.aux_singlyCancellativeA2_weightedSquare_eq_source
    (k d : ℕ) (hk : 1 ≤ k) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ)
    (hsource : Integrable (fun s : aux_singlyCancellativeA2GroupedSource k d =>
      aux_singlyCancellativeA2SourceKernelFactor k d rho phi s *
        aux_singlyCancellativeA2SourceCornerProduct k d hk (fun i x => F i x) s)) :
    (∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k,
      |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k rho p| *
        aux_singlyCancellativeCSRawA (k + 1 + d) k hk (by omega) phi F p| ^ (2 : ℝ)) =
      ∫ s : aux_singlyCancellativeA2GroupedSource k d,
        aux_singlyCancellativeA2SourceKernelFactor k d rho phi s *
          aux_singlyCancellativeA2SourceCornerProduct k d hk (fun i x => F i x) s := by sorry
