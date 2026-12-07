-- Prove2me | Theorems.hex_c9.hex_60.Thm_GlobalTheory_Chain_LiftReg_liftProps_obj
-- name    : GlobalTheory.Chain.LiftReg.liftProps_obj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:20:50.435569+00:00
-- url     : https://prove2.me/theorems/c960a057-66c1-5145-9ac4-a09c110711ba
-- title:
--   Lift Reg: lift Props obj
-- statement:
--   The Lift Reg construction uses the lift Props obj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftCuspFormAutomorphicSmoothModerateGrowth.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftCuspFormAutomorphicSmoothModerateGrowth.lean#L11-L12

import Mathlib
import Definitions.hex_6a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspRapidDecayOfSobolev
import Definitions.hex_49.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelModerateGrowthWithSeminormsStatement
import Definitions.hex_18.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RapidDecayLift
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_71.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftCuspFormAutomorphicSmoothModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.LiftReg

theorem GlobalTheory.Chain.LiftReg.liftProps_obj : GlobalTheory.Published.CuspRapidDecay → ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift.LiftProps D := by sorry
