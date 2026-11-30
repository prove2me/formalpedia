-- Prove2me | Theorems.hex_81.hex_d5.Thm_Formalism_MainNotions_flipTwoThree_b_summin_nonneg
-- name    : Formalism.MainNotions.flipTwoThree.b_summin_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:05:25.753613+00:00
-- url     : https://prove2.me/theorems/81d5229b-c253-564f-97f2-63a6daa31e44
-- title:
--   flip Two Three: b summin nonneg
-- statement:
--   The flip Two Three construction uses the b summin nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L25-L30

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
open Formalism.HermitianLattices.TraceIntegrality Formalism.LogVandermondeBounds.flipTwoThree

theorem Formalism.MainNotions.flipTwoThree.b_summin_nonneg {n : ℕ} (lam : Fin (n + 1) → ℤ) (nu : Fin n → ℤ) (h : Formalism.LogVandermondeBounds.flipTwoThree.Interlace lam nu) :
    (0 : ℝ) ≤ ∑ i, ((min (len lam i) (B0 lam nu) : ℤ) : ℝ) := by sorry
