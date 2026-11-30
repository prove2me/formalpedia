-- Prove2me | Theorems.hex_a4.hex_cf.Thm_GlobalTheory_SqIntRep_isClosed_coefGraph
-- name    : GlobalTheory.SqIntRep.isClosed_coefGraph
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:15:51.968472+00:00
-- url     : https://prove2.me/theorems/a4cf06d4-5811-4c32-b4b1-0c254faefab9
-- title:
--   Sq Int Rep: is Closed coef Graph
-- statement:
--   The Sq Int Rep construction uses the is Closed coef Graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/SchurOrthogonalitySquareIntegrable.lean#L80-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/SchurOrthogonalitySquareIntegrable.lean#L80-L97

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.SqIntRep
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type} [Group G] [MeasurableSpace G] {μ : Measure G}
omit [Group G]

theorem GlobalTheory.SqIntRep.isClosed_coefGraph (π : G → (H →L[ℂ] H)) (w : H) :
    IsClosed (coefGraph μ π w : Set (WithLp 2 (H × Lp ℂ 2 μ))) := by sorry
