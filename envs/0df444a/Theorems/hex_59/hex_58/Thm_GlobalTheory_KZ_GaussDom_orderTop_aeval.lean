-- Prove2me | Theorems.hex_59.hex_58.Thm_GlobalTheory_KZ_GaussDom_orderTop_aeval
-- name    : GlobalTheory.KZ.GaussDom.orderTop_aeval
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:50:53.969315+00:00
-- url     : https://prove2.me/theorems/59581028-7207-4bad-87bb-a12178157bad
-- title:
--   Gauss Dom: order Top aeval
-- statement:
--   The Gauss Dom construction uses the order Top aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsValuationSubringGaussModularFunction.lean#L93-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsValuationSubringGaussModularFunction.lean#L93-L125

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e6.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderPfA
import Definitions.hex_30.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringGaussModularFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GaussDom

theorem GlobalTheory.KZ.GaussDom.orderTop_aeval {k : Type} [Field k] (J : HahnSeries ℚ k) (hJ : J.orderTop = ((-1 : ℚ) : WithTop ℚ)) :
    ∀ (n : ℕ) (Q : Polynomial k), Q ≠ 0 → Q.natDegree = n →
      (Polynomial.aeval J Q).orderTop = ((-(n : ℚ) : ℚ) : WithTop ℚ) := by sorry
