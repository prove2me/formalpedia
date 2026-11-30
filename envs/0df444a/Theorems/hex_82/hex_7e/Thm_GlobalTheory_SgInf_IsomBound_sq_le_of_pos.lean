-- Prove2me | Theorems.hex_82.hex_7e.Thm_GlobalTheory_SgInf_IsomBound_sq_le_of_pos
-- name    : GlobalTheory.SgInf.IsomBound.sq_le_of_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:52:20.979003+00:00
-- url     : https://prove2.me/theorems/827ef767-6628-51d0-968c-1a074157158b
-- title:
--   Isom Bound: sq le of pos
-- statement:
--   The Isom Bound construction uses the sq le of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L149-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean#L149-L175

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
omit [Fintype ι]

theorem GlobalTheory.SgInf.IsomBound.sq_le_of_pos {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H) (hH2 : H * H = 1)
    (b' : ι → Fin n → ℂ) (hpos : ∀ y, (∀ i, herm H y (b' i) = 0) → 0 ≤ (herm H y y).re)
    (v w : Fin n → ℂ) (hv : ∀ i, herm H v (b' i) = 0) (hw : ∀ i, herm H w (b' i) = 0)
    (hwv : herm H w v = ((eucl v ^ 2 : ℝ) : ℂ)) (a : ℝ) (ha : 0 < a) (hw2 : eucl w ≤ a * eucl v) :
    eucl v ^ 2 ≤ a ^ 2 * (herm H v v).re := by sorry
