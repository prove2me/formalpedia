-- Prove2me | Theorems.hex_5e.hex_e6.Thm_UpperTheory_TNZ_Grp_step_tensor
-- name    : UpperTheory.TNZ.Grp.step_tensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:14:06.705056+00:00
-- url     : https://prove2.me/theorems/5ee60e65-eb32-5b56-9414-297f89db7c12
-- title:
--   Grp: step tensor
-- statement:
--   The Grp construction uses the step tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Tensor2.lean#L100-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Tensor2.lean#L100-L132

import Definitions.hex_ec.hex_7b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CJDefs
import Definitions.hex_e6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivPiExteriorTensorBlockLevi
import Definitions.hex_c6.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Tensor2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open scoped TensorProduct
open Module
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.Grp.step_tensor {n : ℕ} (G : Grp k n) : G.TensorProductProp := by sorry
