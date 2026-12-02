-- Prove2me | Theorems.hex_5c.hex_fa.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_scale_cancel
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.scale_cancel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:37:38.821272+00:00
-- url     : https://prove2.me/theorems/5cfa3d8a-be6c-56a0-9c84-2db602b2cc36
-- title:
--   Trace Integrality: scale cancel
-- statement:
--   The Trace Integrality construction uses the scale cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L295-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L295-L303

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.scale_cancel (n d T : ℕ) (hT : 0 < T) (x : MvPolynomial (Fin (n + 1) × Fin n) ℂ)
    (hx : ∀ m ∈ x.support, rowDeg m (Fin.last n) = d) :
    rowAct ℂ (scaleMat n T) (rowAct ℂ (Formalism.BranchingDeterminantCap.zScale n (1 / Real.sqrt T)) x) = x := by sorry
