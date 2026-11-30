-- Prove2me | Theorems.hex_8e.hex_c8.Thm_Auto_aux_singlyCancellativeA2_sourceCorner_eq_AProduct
-- name    : Auto.aux_singlyCancellativeA2_sourceCorner_eq_AProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:07.779139+00:00
-- url     : https://prove2.me/theorems/8ec8af6c-d47b-472a-a07a-8b02e6498e84
-- title:
--   Auto: aux singly Cancellative A2 source Corner eq AProduct
-- statement:
--   Auxiliary identification of the two source corner products in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  It is used by
--   `aux_singlyCancellativeA2_sourceIntegrand_eq_weightedAProduct` in the proof
--   of `aux_memLp_singlyCancellativeCSRawA_of_integrable_source`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5485-L5498
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5485-L5498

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

theorem Auto.aux_singlyCancellativeA2_sourceCorner_eq_AProduct (k d : ℕ) (hk : 1 ≤ k)
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ)
    (p : aux_singlyCancellativeA2GroupedSource k d) :
    aux_singlyCancellativeA2SourceCornerProduct k d hk (fun i x => F i x) p =
      aux_singlyCancellativeAProduct (k + 1 + d) k hk (by omega) F
        (p.1.1.1.1, p.1.1.2.1) p.1.1.1.2 (aux_oldPrismTail k d p.1.2) *
      aux_singlyCancellativeAProduct (k + 1 + d) k hk (by omega) F
        (p.1.1.1.1, p.1.1.2.1) p.1.1.2.2 (aux_oldPrismTail k d p.1.2) := by sorry
