-- Prove2me | Theorems.hex_52.hex_e6.Thm_GlobalTheory_PMon_Twist_scalGL_mul_val
-- name    : GlobalTheory.PMon.Twist.scalGL_mul_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:53:34.073905+00:00
-- url     : https://prove2.me/theorems/52e642d7-1750-5d06-8746-450b2d366ae3
-- title:
--   Twist: scal GL mul val
-- statement:
--   The Twist construction uses the scal GL mul val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScalGLCommute.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScalGLCommute.lean#L21-L23

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_d5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScalGLCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Twist

theorem GlobalTheory.PMon.Twist.scalGL_mul_val {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] (u : Rˣ) (M : GL n R) :
    ((scalGL n u * M : GL n R) : Matrix n n R) = (u : R) • (M : Matrix n n R) := by sorry
