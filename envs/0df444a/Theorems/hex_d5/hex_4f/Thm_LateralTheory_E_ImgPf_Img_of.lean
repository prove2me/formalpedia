-- Prove2me | Theorems.hex_d5.hex_4f.Thm_LateralTheory_E_ImgPf_Img_of
-- name    : LateralTheory.E.ImgPf.Img_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:55:09.681588+00:00
-- url     : https://prove2.me/theorems/d54f4505-f073-5a32-9ef7-1a6508d89c8d
-- title:
--   Img Pf: Img of
-- statement:
--   The Img Pf construction uses the Img of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ImgOf.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ImgOf.lean#L8-L16

import Definitions.hex_63.hex_bc.Def_Development_EtaleCohomology_EtaleSheaves_ChowCut
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_19.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_ImgOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.ImgPf

theorem LateralTheory.E.ImgPf.Img_of : LateralTheory.E.ChowCut.Img := by sorry
