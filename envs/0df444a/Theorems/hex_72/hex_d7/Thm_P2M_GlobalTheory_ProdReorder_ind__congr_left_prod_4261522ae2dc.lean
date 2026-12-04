-- Prove2me | Theorems.hex_72.hex_d7.Thm_P2M_GlobalTheory_ProdReorder_ind__congr_left_prod_4261522ae2dc
-- name    : P2M_GlobalTheory_ProdReorder_ind__congr_left_prod_4261522ae2dc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:42:28.984858+00:00
-- url     : https://prove2.me/theorems/72d7c08a-d5e0-5efc-8fd0-ce8e4bbb68c4
-- title:
--   P2 M Global Theory Prod Reorder ind  congr left prod 4261522ae2dc: P2 M Global Theory Prod Reorder ind  congr left prod 4261522ae2dc
-- statement:
--   The P2 M Global Theory Prod Reorder ind  congr left prod 4261522ae2dc construction uses the P2 M Global Theory Prod Reorder ind  congr left prod 4261522ae2dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MultiProdHeadComp.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MultiProdHeadComp.lean#L24-L30

import Mathlib
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_78.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdHeadComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead
open scoped TensorProduct
open GlobalTheory GlobalTheory.ProdReorder
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V₀ V₁ V₂ V₃ V₄ V₅ : Type} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup V₃] [Module ℂ V₃] [AddCommGroup V₄] [Module ℂ V₄]
  [AddCommGroup V₅] [Module ℂ V₅]

theorem P2M_GlobalTheory_ProdReorder_ind__congr_left_prod_4261522ae2dc {a b c N M : ℕ} (h : M + c = N) (h' : a + b = M)
    (ρ₁ : Representation ℂ (GL (Fin a) k) V₁) (ρ₂ : Representation ℂ (GL (Fin b) k) V₂)
    (ρ₃ : Representation ℂ (GL (Fin c) k) V₃) (μ : Representation ℂ (GL (Fin M) k) V₀)
    (φ : Nonempty (μ.Equiv (ind₂ (stdSum h') (extTensor ρ₁ ρ₂)))) :
    Nonempty ((ind₂ (stdSum h) (extTensor μ ρ₃)).Equiv
      (ind₂ (stdSum h) (extTensor (ind₂ (stdSum h') (extTensor ρ₁ ρ₂)) ρ₃))) := by sorry

alias «GlobalTheory».«ProdReorder».«ind₂_congr_left_prod» := P2M_GlobalTheory_ProdReorder_ind__congr_left_prod_4261522ae2dc
