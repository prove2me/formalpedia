-- Prove2me | Theorems.hex_d7.hex_37.Thm_Formalism_MainNotions_flipTwoThree_b_hook_eq
-- name    : Formalism.MainNotions.flipTwoThree.b_hook_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:03:31.164145+00:00
-- url     : https://prove2.me/theorems/d737cacf-eb64-5419-85f3-e38c3366aa3e
-- title:
--   flip Two Three: b hook eq
-- statement:
--   The flip Two Three construction uses the b hook eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L632-L637
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L632-L637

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

theorem Formalism.MainNotions.flipTwoThree.b_hook_eq {N : ℕ} (nu : Fin N → ℚ) (h : ∀ i, 0 ≤ ⌊nu i⌋) :
    hook nu = Formalism.LogVandermondeBounds.flipTwoThree.hookF (fun i => ⌊nu i⌋.toNat) := by sorry
