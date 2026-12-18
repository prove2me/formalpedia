-- Prove2me | Theorems.hex_66.hex_eb.Thm_GlobalTheory_TwV_levAt_mat
-- name    : GlobalTheory.TwV.levAt_mat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:26:34.784393+00:00
-- url     : https://prove2.me/theorems/66ebdc71-031a-5a6b-b84a-ee10110a5382
-- title:
--   Tw V: lev At mat
-- statement:
--   The Tw V construction uses the lev At mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumLevelEquivarianceAtMatrixSteps.lean#L18-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumLevelEquivarianceAtMatrixSteps.lean#L18-L77

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_86.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointMulLevelSameDecorationStatement
import Definitions.hex_08.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelMovedPointFramesMatrixStepsStatement
import Definitions.hex_52.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacterDetLevelEqLocalTameProductStatement
import Definitions.hex_f2.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumLevelEquivarianceAtMatrixSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV
set_option maxHeartbeats 1000000

theorem GlobalTheory.TwV.levAt_mat : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a =>
    PtEx A a → MuLaw t u μ dtU → ∀ i hi, i < t.m2 → PtAway A a i hi → LevAt A dtU a i hi) := by sorry
