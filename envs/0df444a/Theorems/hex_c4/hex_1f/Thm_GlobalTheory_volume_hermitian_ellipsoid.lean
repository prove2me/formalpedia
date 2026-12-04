-- Prove2me | Theorems.hex_c4.hex_1f.Thm_GlobalTheory_volume_hermitian_ellipsoid
-- name    : GlobalTheory.volume_hermitian_ellipsoid
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:03:59.21468+00:00
-- url     : https://prove2.me/theorems/c41fd906-5cc6-4bd7-a14c-c2b260ac9e75
-- title:
--   Global Theory: volume hermitian ellipsoid
-- statement:
--   The Global Theory construction uses the volume hermitian ellipsoid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeHermitianEllipsoid.lean#L46-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeHermitianEllipsoid.lean#L46-L72

import Mathlib
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeHermitianEllipsoid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
open GlobalTheory
open Matrix
open scoped MatrixOrder

theorem GlobalTheory.volume_hermitian_ellipsoid : ∀ (g : ℕ) (Hm : Matrix (Fin g) (Fin g) ℂ) (r : ℝ), Hm.PosDef → 0 < r →
    volume {w : Fin g → ℂ | (w ⬝ᵥ Hm.mulVec (star w)).re < r ^ 2} =
      ENNReal.ofReal (Real.pi ^ g * r ^ (2 * g) / (g.factorial * Hm.det.re)) := by sorry
