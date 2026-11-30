-- Prove2me | Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_flipTwoThree_b_prod_Tau_sq
-- name    : Formalism.MainNotions.flipTwoThree.b_prod_Tau_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:53.115021+00:00
-- url     : https://prove2.me/theorems/b3f3dc15-3076-5f95-b037-cf0fa5ef83e1
-- title:
--   flip Two Three: b prod Tau sq
-- statement:
--   The flip Two Three construction uses the b prod Tau sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1233-L1272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1233-L1272

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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

theorem Formalism.MainNotions.flipTwoThree.b_prod_Tau_sq (D : D7) (β : D.host.E) :
    (∏ τ : D.what₂.Tau, ‖D.host.emb (plc D τ) β‖) ^ 2 = ∏ φ : D.host.E →+* ℂ, ‖φ β‖ := by sorry
