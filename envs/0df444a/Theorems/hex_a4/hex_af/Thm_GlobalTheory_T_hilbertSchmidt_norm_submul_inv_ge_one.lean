-- Prove2me | Theorems.hex_a4.hex_af.Thm_GlobalTheory_T_hilbertSchmidt_norm_submul_inv_ge_one
-- name    : GlobalTheory.T.hilbertSchmidt_norm_submul_inv_ge_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:40:03.885389+00:00
-- url     : https://prove2.me/theorems/a4afc68f-360b-5f69-ac0d-aa37281ffab4
-- title:
--   T: hilbert Schmidt norm submul inv ge one
-- statement:
--   The T construction uses the hilbert Schmidt norm submul inv ge one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HilbertSchmidtNormSubmulInvGeOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HilbertSchmidtNormSubmulInvGeOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_bd.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HilbertSchmidtNormSubmulInvGeOne
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_5d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HilbertSchmidtNormSubmulInvGeOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hilbertSchmidt_norm_submul_inv_ge_one : Formalism.FourierDecayAlt.ThreeDimData.NormInv := by sorry
