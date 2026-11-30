-- Prove2me | Theorems.hex_4d.hex_77.Thm_GlobalTheory_SgInf_IsomBound_herm_sub_proj
-- name    : GlobalTheory.SgInf.IsomBound.herm_sub_proj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:17:28.204657+00:00
-- url     : https://prove2.me/theorems/4d77179b-8b07-5f15-8438-4cc00afb320b
-- title:
--   Isom Bound: herm sub proj
-- statement:
--   The Isom Bound construction uses the herm sub proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L183-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L183-L189

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegularPosCompl
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.IsomBound
open GlobalTheory.SgInf.FrameBound
variable {n : ℕ} {ι : Type} [Fintype ι]
variable [DecidableEq ι]

theorem GlobalTheory.SgInf.IsomBound.herm_sub_proj {H : Matrix (Fin n) (Fin n) ℂ} {b : ι → Fin n → ℂ} {Ti : Matrix ι ι ℂ}
    (hTi : gram H b * Ti = 1) (u : Fin n → ℂ) (m : ι) : herm H (u - proj H b Ti u) (b m) = 0 := by sorry
