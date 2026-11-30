-- Prove2me | Theorems.hex_60.hex_d0.Thm_LateralTheory_CohomologicalPurity_DictPf_LeafDbl_pf
-- name    : LateralTheory.CohomologicalPurity.DictPf.LeafDbl_pf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:49:15.289453+00:00
-- url     : https://prove2.me/theorems/60d0fe81-ca01-536a-977b-0307128a6587
-- title:
--   Dict Pf: Leaf Dbl pf
-- statement:
--   The Dict Pf construction uses the Leaf Dbl pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPfDbl.lean#L8-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDictPfDbl.lean#L8-L37

import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
import Definitions.hex_13.hex_b1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPfDbl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf

theorem LateralTheory.CohomologicalPurity.DictPf.LeafDbl_pf : LeafDbl := by sorry
