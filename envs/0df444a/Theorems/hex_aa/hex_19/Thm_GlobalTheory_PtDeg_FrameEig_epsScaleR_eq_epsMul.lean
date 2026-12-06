-- Prove2me | Theorems.hex_aa.hex_19.Thm_GlobalTheory_PtDeg_FrameEig_epsScaleR_eq_epsMul
-- name    : GlobalTheory.PtDeg.FrameEig.epsScaleR_eq_epsMul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:56:13.22433+00:00
-- url     : https://prove2.me/theorems/aa191e0d-fa53-5d78-ba71-2061dd6140a5
-- title:
--   Frame Eig: eps Scale R eq eps Mul
-- statement:
--   The Frame Eig construction uses the eps Scale R eq eps Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FramedPointCoordinatesMemSpanEigenLattice.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FramedPointCoordinatesMemSpanEigenLattice.lean#L36-L36

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinates
import Definitions.hex_0f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegers
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_71.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFramesDifferByUnit
import Definitions.hex_fb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramedPointCoordinatesMemSpanEigenLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.Frames
open ReciprocityTheory.ChartRestriction.G
noncomputable section
open GlobalTheory GlobalTheory.PtDeg GlobalTheory.PtDeg.FrameEig

theorem GlobalTheory.PtDeg.FrameEig.epsScaleR_eq_epsMul {R : Type} [CommRing R] (a : R) : epsScaleR a = epsMul a := by sorry
