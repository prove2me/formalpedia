-- Prove2me | Theorems.hex_6e.hex_7a.Thm_Formalism_MainNotions_flipTwoThree_familyMass_of_massCount
-- name    : Formalism.MainNotions.flipTwoThree.familyMass_of_massCount
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:34:20.871161+00:00
-- url     : https://prove2.me/theorems/6e7af37c-ccc5-5fcf-b65a-85f3fb29b74d
-- title:
--   flip Two Three: family Mass of mass Count
-- statement:
--   The flip Two Three construction uses the family Mass of mass Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1842-L1846
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1842-L1846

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
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.flipTwoThree.familyMass_of_massCount {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C₀ : ℝ) (h2 : 2 ≤ C₀) (h : MsCountF Fm C₀) : ConclusionF1 Fm := by sorry
