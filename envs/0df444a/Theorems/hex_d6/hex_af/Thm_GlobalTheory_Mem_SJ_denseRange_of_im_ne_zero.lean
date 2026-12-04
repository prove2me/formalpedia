-- Prove2me | Theorems.hex_d6.hex_af.Thm_GlobalTheory_Mem_SJ_denseRange_of_im_ne_zero
-- name    : GlobalTheory.Mem.SJ.denseRange_of_im_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:57:57.919153+00:00
-- url     : https://prove2.me/theorems/d6af9c8c-71bd-5433-a155-249e9beb4b90
-- title:
--   SJ: dense Range of im ne zero
-- statement:
--   The SJ construction uses the dense Range of im ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DenseRangeOfImNeZero.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DenseRangeOfImNeZero.lean#L9-L27

import Mathlib
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
import Definitions.hex_56.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeOfImNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links NumberField GlobalTheory.Mem.SJ
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SJ

theorem GlobalTheory.Mem.SJ.denseRange_of_im_ne_zero {K : Type} [Field K] [CharZero K] (σ : K →+* ℂ) (h : ∃ a, (σ a).im ≠ 0) :
    DenseRange σ := by sorry
