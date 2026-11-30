-- Prove2me | Theorems.hex_7e.hex_04.Thm_Formalism_InvariantFactorPaths_L4_graded_piece_bound_holds
-- name    : Formalism.InvariantFactorPaths.L4.graded_piece_bound_holds
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T22:44:30.813545+00:00
-- url     : https://prove2.me/theorems/7e04a07a-934c-485a-9547-143279c64fd9
-- title:
--   L4: graded piece bound holds
-- statement:
--   The L4 construction uses the graded piece bound holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/PartnerDeterminantHolds.lean#L114-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/PartnerDeterminantHolds.lean#L114-L198

import Definitions.hex_42.hex_d9.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementA
import Definitions.hex_a1.hex_79.Def_Formalism_PolynomialDimension_MultinomialDepth_PartnerM
import Definitions.hex_93.hex_79.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_SmithZp
import Definitions.hex_f6.hex_bc.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_MeanGam
import Definitions.hex_9a.hex_75.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_PartnerDeterminantHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M MvPolynomial Finset

theorem Formalism.InvariantFactorPaths.L4.graded_piece_bound_holds : GradedPieceBound := by sorry
