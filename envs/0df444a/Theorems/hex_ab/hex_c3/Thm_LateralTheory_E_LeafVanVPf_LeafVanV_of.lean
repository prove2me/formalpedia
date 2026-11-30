-- Prove2me | Theorems.hex_ab.hex_c3.Thm_LateralTheory_E_LeafVanVPf_LeafVanV_of
-- name    : LateralTheory.E.LeafVanVPf.LeafVanV_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:15.052219+00:00
-- url     : https://prove2.me/theorems/abc3a226-ebd4-5bbb-afaa-2845a3b12e89
-- title:
--   Leaf Van VPf: Leaf Van V of
-- statement:
--   The Leaf Van VPf construction uses the Leaf Van V of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanVPf.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafVanVPf.lean#L53-L60

import Definitions.hex_fb.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanStalk
import Definitions.hex_a2.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanVPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafVanVPf

theorem LateralTheory.E.LeafVanVPf.LeafVanV_of : LateralTheory.E.LeafVan0Pf.LeafVanV := by sorry
