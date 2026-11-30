-- Prove2me | Theorems.hex_69.hex_2d.Thm_GlobalTheory_ValuativeQuotient_main
-- name    : GlobalTheory.ValuativeQuotient.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:24:20.737836+00:00
-- url     : https://prove2.me/theorems/692d9d91-969b-5727-aca0-ca654a740a18
-- title:
--   Valuative Quotient: main
-- statement:
--   The Valuative Quotient construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsAlt.lean#L8-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsAlt.lean#L8-L60

import Mathlib
import Definitions.hex_80.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.ValuativeQuotient
attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem GlobalTheory.ValuativeQuotient.main : ∀ (V K B : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Field K]
    [Algebra V K] [IsFractionRing V K] [CommRing B] [Algebra V B] (JK : Ideal (K ⊗[V] B)),
    ∃! J : Ideal B, Module.Flat V (B ⧸ J) ∧
      J.map (Algebra.TensorProduct.includeRight : B →ₐ[V] K ⊗[V] B) = JK := by sorry
