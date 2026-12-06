-- Prove2me | Theorems.hex_4e.hex_12.Thm_GlobalTheory_FrameStab_mem_stabU_of_conjTranspose_mul
-- name    : GlobalTheory.FrameStab.mem_stabU_of_conjTranspose_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:15:56.362315+00:00
-- url     : https://prove2.me/theorems/4e123911-a320-5445-bf71-ecd17b29a949
-- title:
--   Frame Stab: mem stab U of conj Transpose mul
-- statement:
--   The Frame Stab construction uses the mem stab U of conj Transpose mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameMatrixMemUnipotentStabilizerFrameGram.lean#L73-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameMatrixMemUnipotentStabilizerFrameGram.lean#L73-L80

import Mathlib
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatCoordCont
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_2e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingAffine
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_e1.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBPin
import Definitions.hex_6a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabUMapEqOfRoots
import Definitions.hex_9a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameMatrixMemUnipotentStabilizerFrameGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Matrix
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.FrameStab
open Formalism.L2.SG.RealObj
variable {n m r : ℕ}

theorem GlobalTheory.FrameStab.mem_stabU_of_conjTranspose_mul {N : ℕ} {Z P M : Matrix (Fin N) (Fin N) ℂ} (hZ : IsUnit Z.det)
    (hP : Formalism.MainNotions.S.IsUpUni P) (hM : Formalism.MainNotions.S.IsUpUni M) (h : Pᴴ * (Z * M) = Z) :
    M ∈ GlobalTheory.LoopV.stabU Z := by sorry
