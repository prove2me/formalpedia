-- Prove2me | Theorems.hex_c0.hex_d7.Thm_GlobalTheory_HCAlpha_chart_lapOp_eqOn_invSet
-- name    : GlobalTheory.HCAlpha.chart_lapOp_eqOn_invSet
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:56:11.103883+00:00
-- url     : https://prove2.me/theorems/c0d7f741-17af-593e-9503-9c97da6350fd
-- title:
--   HCAlpha: chart lap Op eq On inv Set
-- statement:
--   The HCAlpha construction uses the chart lap Op eq On inv Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartLeftInvariantLaplacianOpPowEqIterate.lean#L36-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartLeftInvariantLaplacianOpPowEqIterate.lean#L36-L47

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

theorem GlobalTheory.HCAlpha.chart_lapOp_eqOn_invSet (φ : Sm E a) (g : GA E a) :
    Set.EqOn (chart (lapOp E a φ).1 g) (lapF E a (chart φ.1 g)) (invSet E a) := by sorry
