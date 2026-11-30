-- Prove2me | Theorems.hex_85.hex_f2.Thm_LateralTheory_E_LeafOneLocPf_LeafOneLoc_of
-- name    : LateralTheory.E.LeafOneLocPf.LeafOneLoc_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:41:41.135061+00:00
-- url     : https://prove2.me/theorems/85f2b3fa-4456-591b-ba82-8ca7fa12cae4
-- title:
--   Leaf One Loc Pf: Leaf One Loc of
-- statement:
--   The Leaf One Loc Pf construction uses the Leaf One Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOneLocPf.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOneLocPf.lean#L33-L38

import Definitions.hex_08.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafRingUnitPf
import Definitions.hex_8e.hex_89.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafOneLocPf

theorem LateralTheory.E.LeafOneLocPf.LeafOneLoc_of (hprim : LeafPrimLoc) : LateralTheory.E.LeafRingUnitPf.LeafOneLoc := by sorry
