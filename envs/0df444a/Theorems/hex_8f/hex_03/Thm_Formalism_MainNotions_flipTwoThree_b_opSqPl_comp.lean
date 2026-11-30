-- Prove2me | Theorems.hex_8f.hex_03.Thm_Formalism_MainNotions_flipTwoThree_b_opSqPl_comp
-- name    : Formalism.MainNotions.flipTwoThree.b_opSqPl_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:03:35.787202+00:00
-- url     : https://prove2.me/theorems/8f030760-36aa-5cdc-b1b3-992d58c33f71
-- title:
--   flip Two Three: b op Sq Pl comp
-- statement:
--   The flip Two Three construction uses the b op Sq Pl comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L547-L552
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L547-L552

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

theorem Formalism.MainNotions.flipTwoThree.b_opSqPl_comp (D : D7) (A B C : HLat D.what₂.LL) (hB : B.Good) (v : InfinitePlace D.what₂.LL)
    (φ : A.V →ₗ[D.what₂.LL] B.V) (ψ : B.V →ₗ[D.what₂.LL] C.V) :
    opSqPl D A C v (ψ.comp φ) ≤ opSqPl D B C v ψ * opSqPl D A B v φ := by sorry
