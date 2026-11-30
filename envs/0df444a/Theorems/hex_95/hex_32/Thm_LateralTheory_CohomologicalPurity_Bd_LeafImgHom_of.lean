-- Prove2me | Theorems.hex_95.hex_32.Thm_LateralTheory_CohomologicalPurity_Bd_LeafImgHom_of
-- name    : LateralTheory.CohomologicalPurity.Bd.LeafImgHom_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:32:11.225198+00:00
-- url     : https://prove2.me/theorems/9532a1ab-1ec0-5bb2-a807-2e065450de5c
-- title:
--   Bd: Leaf Img Hom of
-- statement:
--   The Bd construction uses the Leaf Img Hom of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafImgHomPf.lean#L19-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafImgHomPf.lean#L19-L42

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_c1.hex_14.Def_Development_EtaleCohomology_CohomologicalPurity_LeafImgHomPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd

theorem LateralTheory.CohomologicalPurity.Bd.LeafImgHom_of (hG : LeafGen) : LeafImgHom := by sorry
