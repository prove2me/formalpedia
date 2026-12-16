-- Prove2me | Theorems.hex_d7.hex_6a.Thm_GlobalTheory_T_chartPoint_mul_level_same_decoration
-- name    : GlobalTheory.T.chartPoint_mul_level_same_decoration
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:30:34.269413+00:00
-- url     : https://prove2.me/theorems/d76a2777-2b3c-5a1a-a3b5-b9b22b8e2106
-- title:
--   T: chart Point mul level same decoration
-- statement:
--   The T construction uses the chart Point mul level same decoration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartPointMulLevelSameDecorationStatement.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartPointMulLevelSameDecorationStatement.lean#L8-L12

import Mathlib
import Definitions.hex_b3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointMulLevelSameDecoration
import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_86.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointMulLevelSameDecorationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chartPoint_mul_level_same_decoration : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a =>
    ∀ j (hj : j ≤ D.R.m) (β : (St j hj).Ch) (x x₁ : UA D j hj) (κ : ((St j hj).K β).lev.U), x₁.1 = x.1 * κ.1 →
    ∀ p p₁, IsPtAd A a j hj β x p → IsPtAd A a j hj β x₁ p₁ →
      p₁.deco.1.N = p.deco.1.N ∧ ∀ P w, p₁.deco.1.f P w = p.deco.1.f P w) := by sorry
