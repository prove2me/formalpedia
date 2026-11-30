-- Prove2me | Theorems.hex_71.hex_fe.Thm_Formalism_MainNotions_DiscreteSeriesWeylDimension_dimPiU_eq
-- name    : Formalism.MainNotions.DiscreteSeriesWeylDimension.dimPiU_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:48:32.519614+00:00
-- url     : https://prove2.me/theorems/71fea57b-b109-509b-a94c-724fc192e172
-- title:
--   Discrete Series Weyl Dimension: dim Pi U eq
-- statement:
--   The Discrete Series Weyl Dimension construction uses the dim Pi U eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DiscreteSeriesWeylDimension.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/DiscreteSeriesWeylDimension.lean#L25-L33

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_51.hex_b9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLx
import Mathlib
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset
open scoped Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DiscreteSeriesWeylDimension
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.DiscreteSeriesWeylDimension.dimPiU_eq (hW : LocalBesselAndTopKernel.AdmittedWeylDimension) {k : ℕ} {u : Fin k → ℝ} (hu : StrictAnti u) (hE : HasTypeU k u) :
    (dimPiU k u : ℝ) = vand u / ∏ i ∈ Finset.range k, (i.factorial : ℝ) := by sorry
