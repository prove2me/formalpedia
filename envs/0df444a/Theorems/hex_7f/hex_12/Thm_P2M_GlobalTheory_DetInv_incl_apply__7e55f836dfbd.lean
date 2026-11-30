-- Prove2me | Theorems.hex_7f.hex_12.Thm_P2M_GlobalTheory_DetInv_incl_apply__7e55f836dfbd
-- name    : P2M_GlobalTheory_DetInv_incl_apply__7e55f836dfbd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:37:39.232928+00:00
-- url     : https://prove2.me/theorems/7f12d8a8-5005-464a-be3f-e99f85592149
-- title:
--   P2 M Global Theory Det Inv incl apply  7e55f836dfbd: P2 M Global Theory Det Inv incl apply  7e55f836dfbd
-- statement:
--   The P2 M Global Theory Det Inv incl apply  7e55f836dfbd construction uses the P2 M Global Theory Det Inv incl apply  7e55f836dfbd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrDeterminantFrameRank.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrDeterminantFrameRank.lean#L18-L18

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_52.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrdersStatement
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMapsEigenspacesStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Definitions.hex_c0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantFrameRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
variable {O : Type} [CommRing O] {C : Type} [Field C] [Algebra O C]

theorem P2M_GlobalTheory_DetInv_incl_apply__7e55f836dfbd (h : ℕ) (l : Fin h → O) : incl C h l = fun i => algebraMap O C (l i) := by sorry

alias «GlobalTheory».«DetInv».«incl_apply'» := P2M_GlobalTheory_DetInv_incl_apply__7e55f836dfbd
