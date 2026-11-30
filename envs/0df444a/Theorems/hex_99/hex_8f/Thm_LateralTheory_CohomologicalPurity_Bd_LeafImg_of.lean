-- Prove2me | Theorems.hex_99.hex_8f.Thm_LateralTheory_CohomologicalPurity_Bd_LeafImg_of
-- name    : LateralTheory.CohomologicalPurity.Bd.LeafImg_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:36:41.278136+00:00
-- url     : https://prove2.me/theorems/998fe593-2865-5a95-84ad-0e9524369e97
-- title:
--   Bd: Leaf Img of
-- statement:
--   The Bd construction uses the Leaf Img of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafImgPf.lean#L117-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafImgPf.lean#L117-L135

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_e2.hex_ca.Def_Development_EtaleCohomology_CohomologicalPurity_LeafImgPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
open ImgPf

theorem LateralTheory.CohomologicalPurity.Bd.LeafImg_of (hI : LeafImgHom) : LeafImg := by sorry
