-- Prove2me | Theorems.hex_4b.hex_09.Thm_GlobalTheory_SgInf_IsomBound_herm_mulVec_mulVec
-- name    : GlobalTheory.SgInf.IsomBound.herm_mulVec_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:52:22.4162+00:00
-- url     : https://prove2.me/theorems/4b09dbcb-8243-52a7-ba8e-a8f31d93b0b8
-- title:
--   Isom Bound: herm mul Vec mul Vec
-- statement:
--   The Isom Bound construction uses the herm mul Vec mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L225-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L225-L229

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

theorem GlobalTheory.SgInf.IsomBound.herm_mulVec_mulVec {H s : Matrix (Fin n) (Fin n) ℂ} (hs : sᴴ * H * s = H) (x y : Fin n → ℂ) :
    herm H (s *ᵥ x) (s *ᵥ y) = herm H x y := by sorry
