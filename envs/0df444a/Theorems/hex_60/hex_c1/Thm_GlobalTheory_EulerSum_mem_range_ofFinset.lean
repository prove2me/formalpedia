-- Prove2me | Theorems.hex_60.hex_c1.Thm_GlobalTheory_EulerSum_mem_range_ofFinset
-- name    : GlobalTheory.EulerSum.mem_range_ofFinset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:08:58.65649+00:00
-- url     : https://prove2.me/theorems/60c19cb2-8b05-4474-840b-c1cebabd573d
-- title:
--   Euler Sum: mem range of Finset
-- statement:
--   The Euler Sum construction uses the mem range of Finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdTsumEqTsumIndicatorEnnreal.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdTsumEqTsumIndicatorEnnreal.lean#L34-L41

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

theorem GlobalTheory.EulerSum.mem_range_ofFinset (S : Finset I) (l : I →₀ X) (hl : l.support ⊆ S) :
    l ∈ Set.range (ofFinset S) := by sorry
