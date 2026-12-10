-- Prove2me | Theorems.hex_56.hex_20.Thm_GlobalTheory_T_countParameterConditions_of_sizeHypotheses
-- name    : GlobalTheory.T.countParameterConditions_of_sizeHypotheses
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T05:17:42.653073+00:00
-- url     : https://prove2.me/theorems/56206a19-e4ea-5ec6-a449-7f0aad41a4cc
-- title:
--   T: count Parameter Conditions of size Hypotheses
-- statement:
--   The T construction uses the count Parameter Conditions of size Hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountParameterConditionsOfSizeHypothesesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountParameterConditionsOfSizeHypothesesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountParameterConditionsOfSizeHypotheses
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_0a.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_CountT
import Definitions.hex_2a.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ResidEvFree
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountParameterConditionsOfSizeHypothesesStatement
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.countParameterConditions_of_sizeHypotheses : ∀ (D : D7) (L : SizeData₂ D) (C' Cl Cg cb Cu cT CT : ℝ) (n0 : ℕ) (A C cb7 : ℝ), 0 ≤ C → 0 < cb7 → 2 * Cg ≤ A → (n0 : ℝ) ≤ D.R.k → 2 ≤ Cl → 2 * C ≤ Cl → Real.log L.sc.L ≤ cb7 * D.R.k → ArithmeticConditionsOfDatum D → StandingHypotheses D L C' Cl Cg cb Cu cT CT → AdmissibleBoundsFromSource.CountTheoremHypotheses D L n0 A C cb7 ∧ 4 * D.R.r < D.host.g 1 := by sorry
