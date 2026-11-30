-- Prove2me | Theorems.hex_59.hex_5f.Thm_GlobalTheory_InertContent_inv_le
-- name    : GlobalTheory.InertContent.inv_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:08:08.990632+00:00
-- url     : https://prove2.me/theorems/595fabfd-ff0e-4aa0-8393-0d8f3ec85c56
-- title:
--   Inert Content: inv le
-- statement:
--   The Inert Content construction uses the inv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InertPrimeDepthContentBoundProof.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InertPrimeDepthContentBoundProof.lean#L68-L76

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_ba.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSumsStatement
import Definitions.hex_b4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FlowProgrammeBoundsAndLowLevelOptimumStatement
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodIntegerPlanLowLevelsBoundStatement
import Definitions.hex_e5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeValueLePlanBlocksStatement
import Definitions.hex_a4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeDepthContentBoundProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.GoodDepth NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
open GlobalTheory GlobalTheory.InertContent

theorem GlobalTheory.InertContent.inv_le {l : ℕ} (hl : 5 ≤ l) : ((l : ℝ) - 1)⁻¹ ≤ 2 * (l : ℝ)⁻¹ ∧ gam l ≤ 2 * (l : ℝ)⁻¹ ∧ 0 ≤ gam l ∧ 0 ≤ rho l := by sorry
