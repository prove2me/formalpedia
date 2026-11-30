-- Prove2me | Theorems.hex_a1.hex_8a.Thm_LateralTheory_E_LeafSecRepPf_LeafSecRep_of
-- name    : LateralTheory.E.LeafSecRepPf.LeafSecRep_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:04:23.206133+00:00
-- url     : https://prove2.me/theorems/a18a5670-abf9-5988-9d0f-7211734adcd2
-- title:
--   Leaf Sec Rep Pf: Leaf Sec Rep of
-- statement:
--   The Leaf Sec Rep Pf construction uses the Leaf Sec Rep of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSecRepPf.lean#L112-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSecRepPf.lean#L112-L117

import Definitions.hex_d1.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism_LeafShIsoOf
import Definitions.hex_c5.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_LeafSecRepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafSecRepPf
open LateralTheory.E.LeafDegCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafShIsoPf LateralTheory.E.LeafShIsoPf.Sh

theorem LateralTheory.E.LeafSecRepPf.LeafSecRep_of : LeafSecRep := by sorry
