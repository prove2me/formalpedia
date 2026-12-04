-- Prove2me | Theorems.hex_75.hex_b1.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_integralityFromMetric_of_orthBasisLat
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.integralityFromMetric_of_orthBasisLat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:57:44.915765+00:00
-- url     : https://prove2.me/theorems/75b1e148-1c14-531b-8e91-e5d106adb1cc
-- title:
--   Symmetric Form Blocks: integrality From Metric of orth Basis Lat
-- statement:
--   The Symmetric Form Blocks construction uses the integrality From Metric of orth Basis Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/IntegralityFromMetricOfOrthBasisLat.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/IntegralityFromMetricOfOrthBasisLat.lean#L29-L31

import Definitions.hex_a2.hex_b4.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfOrthogonalBasis
import Definitions.hex_19.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CommCondition
import Definitions.hex_74.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_IntegralityFromMetricOfOrthBasisLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction

theorem Formalism.MainNotions.G.SymmetricFormBlocks.integralityFromMetric_of_orthBasisLat (D : Formalism.BasicNotions.D7) (hB : OrthBasisLat) (hG : GoodLeSmall) (h : RestWinE D) :
    IntegralityFromMetricForLargeConstants D := by sorry
