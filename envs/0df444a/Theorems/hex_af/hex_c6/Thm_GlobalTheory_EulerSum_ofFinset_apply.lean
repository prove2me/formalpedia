-- Prove2me | Theorems.hex_af.hex_c6.Thm_GlobalTheory_EulerSum_ofFinset_apply
-- name    : GlobalTheory.EulerSum.ofFinset_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:06:42.664633+00:00
-- url     : https://prove2.me/theorems/afc62709-5440-4eff-8689-097ddce0a7d6
-- title:
--   Euler Sum: of Finset apply
-- statement:
--   The Euler Sum construction uses the of Finset apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdTsumEqTsumIndicatorEnnreal.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdTsumEqTsumIndicatorEnnreal.lean#L17-L19

import Mathlib
import Definitions.hex_66.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTupleProdOfSummableNormComplex
import Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumExpNegAbsIntLtTop
import Definitions.hex_35.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdTsumEqTsumIndicatorEnnreal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.EulerSum
variable {I X : Type} [Zero X]

theorem GlobalTheory.EulerSum.ofFinset_apply (S : Finset I) (y : S → X) (i : S) : ofFinset S y i = y i := by sorry
