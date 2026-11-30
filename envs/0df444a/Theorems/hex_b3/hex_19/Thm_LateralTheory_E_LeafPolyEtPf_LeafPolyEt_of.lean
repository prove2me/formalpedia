-- Prove2me | Theorems.hex_b3.hex_19.Thm_LateralTheory_E_LeafPolyEtPf_LeafPolyEt_of
-- name    : LateralTheory.E.LeafPolyEtPf.LeafPolyEt_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:55:30.727379+00:00
-- url     : https://prove2.me/theorems/b319c487-8166-5f43-acdf-72840bc823ce
-- title:
--   Leaf Poly Et Pf: Leaf Poly Et of
-- statement:
--   The Leaf Poly Et Pf construction uses the Leaf Poly Et of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPolyEtPf.lean#L8-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPolyEtPf.lean#L8-L40

import Definitions.hex_ca.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPPf
import Definitions.hex_b6.hex_27.Def_Development_EtaleCohomology_EtaleSheaves_LeafPolyEtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafPolyEtPf

theorem LateralTheory.E.LeafPolyEtPf.LeafPolyEt_of : LateralTheory.E.LeafRoofEtPPf.LeafPolyEt := by sorry
