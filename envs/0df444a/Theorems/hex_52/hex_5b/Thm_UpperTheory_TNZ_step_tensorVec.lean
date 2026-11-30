-- Prove2me | Theorems.hex_52.hex_5b.Thm_UpperTheory_TNZ_step_tensorVec
-- name    : UpperTheory.TNZ.step_tensorVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:39:18.67915+00:00
-- url     : https://prove2.me/theorems/525b586b-8ed2-5315-9b53-3caf1504b890
-- title:
--   TNZ: step tensor Vec
-- statement:
--   The TNZ construction uses the step tensor Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/TensorVector.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/TensorVector.lean#L27-L35

import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
import Definitions.hex_60.hex_b7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open scoped TensorProduct
open UpperTheory UpperTheory.TNZ

theorem UpperTheory.TNZ.step_tensorVec : TensorProductVectors := by sorry
