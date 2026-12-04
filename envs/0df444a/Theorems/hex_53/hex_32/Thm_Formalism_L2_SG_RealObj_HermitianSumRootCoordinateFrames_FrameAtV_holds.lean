-- Prove2me | Theorems.hex_53.hex_32.Thm_Formalism_L2_SG_RealObj_HermitianSumRootCoordinateFrames_FrameAtV_holds
-- name    : Formalism.L2.SG.RealObj.HermitianSumRootCoordinateFrames.FrameAtV_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:37:33.388647+00:00
-- url     : https://prove2.me/theorems/5332ed36-5349-538f-a509-939653f27dc1
-- title:
--   Hermitian Sum Root Coordinate Frames: Frame At V holds
-- statement:
--   The Hermitian Sum Root Coordinate Frames construction uses the Frame At V holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianSumFrames.lean#L73-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianSumFrames.lean#L73-L96

import Mathlib
import Definitions.hex_2e.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RootCoordinateFrames
import Definitions.hex_75.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianBlockSpans
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_de.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianSumFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.HermitianSumRootCoordinateFrames
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.HermitianBlockSpans Formalism.L2.SG.RealObj.RootCoordinateFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.RealObj.HermitianSumRootCoordinateFrames.FrameAtV_holds : FrameAtV := by sorry
