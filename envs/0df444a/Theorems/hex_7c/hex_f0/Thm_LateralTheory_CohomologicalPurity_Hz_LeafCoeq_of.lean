-- Prove2me | Theorems.hex_7c.hex_f0.Thm_LateralTheory_CohomologicalPurity_Hz_LeafCoeq_of
-- name    : LateralTheory.CohomologicalPurity.Hz.LeafCoeq_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:43:47.973142+00:00
-- url     : https://prove2.me/theorems/7cf06aab-bd2b-54b9-8c4f-332477758611
-- title:
--   Hz: Leaf Coeq of
-- statement:
--   The Hz construction uses the Leaf Coeq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCoeqPf.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCoeqPf.lean#L50-L58

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_88.hex_34.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCoeqPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz

theorem LateralTheory.CohomologicalPurity.Hz.LeafCoeq_of (hInv : LeafInv) (hComp : LeafComp) : LeafCoeq := by sorry
