-- Prove2me | Theorems.hex_52.hex_c9.Thm_GlobalTheory_TwTop_levAt_top
-- name    : GlobalTheory.TwTop.levAt_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:54:05.566851+00:00
-- url     : https://prove2.me/theorems/52c99145-4449-5adf-bef4-86ed26a0e623
-- title:
--   Tw Top: lev At top
-- statement:
--   The Tw Top construction uses the lev At top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepAdelicDatumLevelEquivariance.lean#L42-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LastStepAdelicDatumLevelEquivariance.lean#L42-L115

import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_45.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartDatumLevelPrimeInvariantMulLevelStatement
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepLocalFactorLevelValuesTypePrimeStatement
import Definitions.hex_96.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnLastStepLocalFactorTwistPrimeLawStatement
import Definitions.hex_43.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepCharacterAtLevelDetMulLocalCharactersStatement
import Definitions.hex_a0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepAdelicDatumLevelEquivariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions Formalism.L2.Ker GlobalTheory.TwU GlobalTheory.TwV
open GlobalTheory GlobalTheory.TwTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.TwTop.levAt_top : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => PtEx A a → MuLaw t u μ dtU →
    ∀ i hi, i = t.m2 + 1 → PtAway A a i hi → LevAt A dtU a i hi) := by sorry
