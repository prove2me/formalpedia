-- Prove2me | Theorems.hex_c2.hex_c4.Thm_GlobalTheory_PtDeg_FrameGen_spMap_dualMap_id
-- name    : GlobalTheory.PtDeg.FrameGen.spMap_dualMap_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:57:11.266387+00:00
-- url     : https://prove2.me/theorems/c2c4714f-b6a7-5e0b-97a4-29b3bc5b5b18
-- title:
--   Frame Gen: sp Map dual Map id
-- statement:
--   The Frame Gen construction uses the sp Map dual Map id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FramedPointGenericFibreCoordinatesEqFrame.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FramedPointGenericFibreCoordinatesEqFrame.lean#L36-L42

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLetterIntegralInIntegralEigenbasis
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_72.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramedPointGenericFibreCoordinatesEqFrame
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.Frames
open GlobalTheory GlobalTheory.PtDeg GlobalTheory.PtDeg.FrameGen

theorem GlobalTheory.PtDeg.FrameGen.spMap_dualMap_id {S : Type} [CommRing S] : spMap (dualMap (RingHom.id S)) = 𝟙 _ := by sorry
