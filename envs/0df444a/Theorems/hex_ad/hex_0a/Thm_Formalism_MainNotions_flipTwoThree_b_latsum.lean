-- Prove2me | Theorems.hex_ad.hex_0a.Thm_Formalism_MainNotions_flipTwoThree_b_latsum
-- name    : Formalism.MainNotions.flipTwoThree.b_latsum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:04:25.721385+00:00
-- url     : https://prove2.me/theorems/ad0a5366-9e9a-5280-ab48-e1122ee443d6
-- title:
--   flip Two Three: b latsum
-- statement:
--   The flip Two Three construction uses the b latsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1121-L1141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1121-L1141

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

theorem Formalism.MainNotions.flipTwoThree.b_latsum (D : D7) (hD : DiffNorm D) (i : ℕ) (s : D.what₂.LL →+* ℂ) (T : Torus D i s) (u : Gx D i → ℂ) :
    Summable (fun y : T.La => Real.exp (-Real.pi * Hq D i s (u + (y : Gx D i → ℂ)))) ∧
    2 ^ gDim D i * ∑' y : T.La, Real.exp (-Real.pi * Hq D i s (u + (y : Gx D i → ℂ))) ≤
      4 ^ gDim D i * (2 + 8 * (gDim D i : ℝ) * D.host.v) ^ gDim D i := by sorry
