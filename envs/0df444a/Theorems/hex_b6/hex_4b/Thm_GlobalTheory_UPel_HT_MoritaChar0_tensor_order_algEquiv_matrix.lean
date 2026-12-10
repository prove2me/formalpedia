-- Prove2me | Theorems.hex_b6.hex_4b.Thm_GlobalTheory_UPel_HT_MoritaChar0_tensor_order_algEquiv_matrix
-- name    : GlobalTheory.UPel.HT.MoritaChar0.tensor_order_algEquiv_matrix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T09:15:17.550383+00:00
-- url     : https://prove2.me/theorems/b64b61bf-cca8-570f-af53-68d71be25275
-- title:
--   Morita Char0: tensor order alg Equiv matrix
-- statement:
--   The Morita Char0 construction uses the tensor order alg Equiv matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorTensorOrderAlgEquivMatrixCharZero.lean#L115-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorTensorOrderAlgEquivMatrixCharZero.lean#L115-L142

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
import Definitions.hex_23.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTensorOrderAlgEquivMatrixCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.MoritaChar0
attribute [local instance] algebraFAlgO algebraOFAlgO

theorem GlobalTheory.UPel.HT.MoritaChar0.tensor_order_algEquiv_matrix : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (k : Type) [Field k]
    [IsAlgClosed k] [CharZero k] [Algebra (𝓞 D.F) k],
    Nonempty ((k ⊗[𝓞 D.F] D.O) ≃ₐ[k] Matrix (Fin D.m) (Fin D.m) k) := by sorry
