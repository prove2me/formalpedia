-- Prove2me | Theorems.hex_d8.hex_b5.Thm_Formalism_MainNotions_flipTwoThree_b_Wnum_one_le
-- name    : Formalism.MainNotions.flipTwoThree.b_Wnum_one_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:04:28.544924+00:00
-- url     : https://prove2.me/theorems/d8b5f76d-15df-5c25-9fb6-10d3e6c396ed
-- title:
--   flip Two Three: b Wnum one le
-- statement:
--   The flip Two Three construction uses the b Wnum one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L17-L23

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

theorem Formalism.MainNotions.flipTwoThree.b_Wnum_one_le {n : ℕ} (lam : Fin (n + 1) → ℤ) (h : Antitone lam) : (1 : ℝ) ≤ (Wnum lam : ℝ) := by sorry
