-- Prove2me | Theorems.hex_80.hex_6f.Thm_P2M_GlobalTheory_ProdReorder_commutes_ind__of_head_76a1c3d528f0
-- name    : P2M_GlobalTheory_ProdReorder_commutes_ind__of_head_76a1c3d528f0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:42:13.859978+00:00
-- url     : https://prove2.me/theorems/806fbcac-2d4e-5762-bb95-fbad60222ac8
-- title:
--   P2 M Global Theory Prod Reorder commutes ind  of head 76a1c3d528f0: P2 M Global Theory Prod Reorder commutes ind  of head 76a1c3d528f0
-- statement:
--   The P2 M Global Theory Prod Reorder commutes ind  of head 76a1c3d528f0 construction uses the P2 M Global Theory Prod Reorder commutes ind  of head 76a1c3d528f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InducedProductCommutesFamilyProduct.lean#L24-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InducedProductCommutesFamilyProduct.lean#L24-L58

import Mathlib
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_4a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InducedProductCommutesFamilyProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ProdReorder
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.ProdReorder
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_ProdReorder_commutes_ind__of_head_76a1c3d528f0 {p d T' T N : ℕ} (x : Irr k p) (y : Irr k d) {W : Type} [AddCommGroup W] [Module ℂ W]
    (R : Representation ℂ (GL (Fin T') k) W) (sR : IsSmooth R) {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (P : Representation ℂ (GL (Fin T) k) Y) (h : d + T' = T) (H : Nonempty (P.Equiv (ind₂ (stdSum h) (extTensor y.π R))))
    (hc : Commutes x y)
    (IH : ∀ M (g₁ : p + T' = M) (g₂ : T' + p = M),
      Nonempty ((ind₂ (stdSum g₁) (extTensor x.π R)).Equiv (ind₂ (stdSum g₂) (extTensor R x.π))))
    (h₁ : p + T = N) (h₂ : T + p = N) :
    Nonempty ((ind₂ (stdSum h₁) (extTensor x.π P)).Equiv (ind₂ (stdSum h₂) (extTensor P x.π))) := by sorry

alias «GlobalTheory».«ProdReorder».«commutes_ind₂_of_head» := P2M_GlobalTheory_ProdReorder_commutes_ind__of_head_76a1c3d528f0
