-- Prove2me | Theorems.hex_50.hex_58.Thm_GlobalTheory_PtDeg_LieModel_spMap_dualMap_id
-- name    : GlobalTheory.PtDeg.LieModel.spMap_dualMap_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:56:44.539652+00:00
-- url     : https://prove2.me/theorems/5058524c-c726-509f-9784-cea91e409a75
-- title:
--   Lie Model: sp Map dual Map id
-- statement:
--   The Lie Model construction uses the sp Map dual Map id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericFibreIntegralTangentInSpanLieBasis.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericFibreIntegralTangentInSpanLieBasis.lean#L23-L24

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLetterIntegralInIntegralEigenbasis
import Definitions.hex_f1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCdvrCompletionIntegralIff
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_81.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreIntegralTangentInSpanLieBasis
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
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory GlobalTheory.CM GlobalTheory.LamT
open GlobalTheory GlobalTheory.PtDeg GlobalTheory.PtDeg.LieModel

theorem GlobalTheory.PtDeg.LieModel.spMap_dualMap_id (R : Type) [CommRing R] : spMap (dualMap (RingHom.id R)) = 𝟙 _ := by sorry
