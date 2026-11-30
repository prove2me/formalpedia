-- Prove2me | Theorems.hex_b3.hex_79.Thm_GlobalTheory_EulerSum_tsum_finsupp_eq_tprod_ennreal
-- name    : GlobalTheory.EulerSum.tsum_finsupp_eq_tprod_ennreal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:08:45.551+00:00
-- url     : https://prove2.me/theorems/b3792923-2573-43ef-9150-c8bdcc00713c
-- title:
--   Euler Sum: tsum finsupp eq tprod ennreal
-- statement:
--   The Euler Sum construction uses the tsum finsupp eq tprod ennreal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdTsumEqTsumIndicatorEnnreal.lean#L103-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdTsumEqTsumIndicatorEnnreal.lean#L103-L105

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

theorem GlobalTheory.EulerSum.tsum_finsupp_eq_tprod_ennreal (f : I → X → ℝ≥0∞) (hf0 : ∀ v, f v 0 = 1) :
    ∑' l : I →₀ X, l.prod f = ∏' v, ∑' x, f v x := by sorry
