-- Prove2me | Theorems.hex_89.hex_11.Thm_GlobalTheory_T_order_positive_along_fibre
-- name    : GlobalTheory.T.order_positive_along_fibre
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:04.190055+00:00
-- url     : https://prove2.me/theorems/89112afb-4e75-5129-aeb1-11516c8a3eef
-- title:
--   T: order positive along fibre
-- statement:
--   The T construction uses the order positive along fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderPositiveAlongFibreStatement.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderPositiveAlongFibreStatement.lean#L8-L11

import Mathlib
import Definitions.hex_b9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderPositiveAlongFibre
import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_46.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderPositiveAlongFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.order_positive_along_fibre : ∀ (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X] (z : X) (t : Γ(X, ⊤)),
    t ∈ GlobalTheory.SteinFibre.under z → t ≠ 0 → Order.coheight z = 1 →
      0 < Scheme.ord (algebraMap Γ(X, ⊤) X.functionField t) z := by sorry
