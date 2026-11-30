-- Prove2me | Theorems.hex_65.hex_a9.Thm_LateralTheory_E_LeafGlueProperPf_normal_spec
-- name    : LateralTheory.E.LeafGlueProperPf.normal_spec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:13:30.519427+00:00
-- url     : https://prove2.me/theorems/65a9cd58-a003-51d9-a5d9-42bd476dd8bf
-- title:
--   Leaf Glue Proper Pf: normal spec
-- statement:
--   The Leaf Glue Proper Pf construction uses the normal spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueProperPf.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueProperPf.lean#L75-L82

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueProperPf

theorem LateralTheory.E.LeafGlueProperPf.normal_spec (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (p : Sp R) :
    IsIntegrallyClosed ((Sp R).presheaf.stalk p) := by sorry
