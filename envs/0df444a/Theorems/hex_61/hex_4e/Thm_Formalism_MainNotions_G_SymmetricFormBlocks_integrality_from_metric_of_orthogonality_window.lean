-- Prove2me | Theorems.hex_61.hex_4e.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_integrality_from_metric_of_orthogonality_window
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.integrality_from_metric_of_orthogonality_window
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:40:49.49115+00:00
-- url     : https://prove2.me/theorems/614e0690-7626-5e6e-831e-5987baeb28c5
-- title:
--   Symmetric Form Blocks: integrality from metric of orthogonality window
-- statement:
--   The Symmetric Form Blocks construction uses the integrality from metric of orthogonality window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/IntegralityFromMetricOfOrthogonalityWindow.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/IntegralityFromMetricOfOrthogonalityWindow.lean#L23-L24

import Definitions.hex_06.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromNineToEight
import Definitions.hex_2c.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestBCdimOfYbc
import Definitions.hex_95.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_IntegralityFromMetricOfOrthogonalityWindow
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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.integrality_from_metric_of_orthogonality_window (D : Formalism.BasicNotions.D7) (hY : RestYbc) (h : OrthogonalityWindowLevelDimOnAdmissible D) : IntegralityFromMetricForLargeConstants D := by sorry
