-- Prove2me | Theorems.hex_b4.hex_f9.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_colength_bound_two_layers
-- name    : Formalism.IrreducibleCountingLemmas.WindowSums.colength_bound_two_layers
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:34:38.73069+00:00
-- url     : https://prove2.me/theorems/b4f96658-31fa-4b53-87b7-39ba2e296d59
-- title:
--   Window Sums: colength bound two layers
-- statement:
--   The Window Sums construction uses the colength bound two layers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/ARCReuse.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/ARCReuse.lean#L22-L22

import Definitions.hex_dc.hex_65.Def_Formalism_PadicSubsetSums_CentralIdempotents_WindowSums
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_cd.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_ContractBij
import Definitions.hex_b3.hex_c8.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_ToolsB
import Definitions.hex_b7.hex_cd.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_FactorialValuationBoundsProofFact
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Mathlib
import Definitions.hex_91.hex_d3.Def_Formalism_GaloisIrreducibility_NoSolvableTransitive
import Definitions.hex_3d.hex_b6.Def_Formalism_ResultantValuation_ResultantAdjugateProofs_Adjugate
import Definitions.hex_56.hex_35.Def_Formalism_ResultantValuation_ResultantAdjugateProofs_Mobius
import Definitions.hex_a9.hex_d3.Def_Formalism_ResultantValuation_ResultantAdjugateProofs_Window
import Definitions.hex_7d.hex_7b.Def_Formalism_ResultantValuation_ResultantAdjugateProofs_Koszul
import Definitions.hex_1f.hex_ca.Def_Formalism_ResultantValuation_ResultantAdjugateProofs_Parabolic
import Definitions.hex_48.hex_55.Def_Formalism_ResultantValuation_BoundedCubic
import Definitions.hex_7d.hex_81.Def_Formalism_ResultantValuation_ResultantAdjugateProofs_Laplace
import Definitions.hex_b1.hex_45.Def_Formalism_ResultantValuation_PrimePairDyadicDisjointAlt
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.WindowSums
open Polynomial

theorem Formalism.IrreducibleCountingLemmas.WindowSums.colength_bound_two_layers : ColengthTwoStep := by sorry
