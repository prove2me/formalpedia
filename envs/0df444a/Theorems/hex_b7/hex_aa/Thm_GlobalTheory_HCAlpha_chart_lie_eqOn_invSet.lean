-- Prove2me | Theorems.hex_b7.hex_aa.Thm_GlobalTheory_HCAlpha_chart_lie_eqOn_invSet
-- name    : GlobalTheory.HCAlpha.chart_lie_eqOn_invSet
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:55:31.51914+00:00
-- url     : https://prove2.me/theorems/b7aa3ea5-6838-5396-939a-9ad6b3af0c73
-- title:
--   HCAlpha: chart lie eq On inv Set
-- statement:
--   The HCAlpha construction uses the chart lie eq On inv Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartLeftInvariantLaplacianOpPowEqIterate.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartLeftInvariantLaplacianOpPowEqIterate.lean#L27-L29

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartLeftInvariantLaplacianOpPowEqIterate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.HCAlpha
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.HCAlpha.chart_lie_eqOn_invSet (X : Lie E a) (φ : Sm E a) (g : GA E a) :
    Set.EqOn (chart (lie E a X φ).1 g) (vecF E a X (chart φ.1 g)) (invSet E a) := by sorry
