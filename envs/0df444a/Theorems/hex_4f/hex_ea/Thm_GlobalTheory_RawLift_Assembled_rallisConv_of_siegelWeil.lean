-- Prove2me | Theorems.hex_4f.hex_ea.Thm_GlobalTheory_RawLift_Assembled_rallisConv_of_siegelWeil
-- name    : GlobalTheory.RawLift.Assembled.rallisConv_of_siegelWeil
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T10:22:13.745718+00:00
-- url     : https://prove2.me/theorems/4fea7512-cd24-50a1-8870-4f737f7a4b31
-- title:
--   Assembled: rallis Conv of siegel Weil
-- statement:
--   The Assembled construction uses the rallis Conv of siegel Weil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RallisConvOfHypotheses.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RallisConvOfHypotheses.lean#L17-L21

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_a4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RallisConvOfSteps
import Definitions.hex_fe.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SwSection
import Definitions.hex_d0.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralNeTopOfBounds
import Definitions.hex_7c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TermInv
import Definitions.hex_41.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KerAbsOfCuspRapidDecay
import Definitions.hex_a0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspKillHolds
import Definitions.hex_7a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OmRatInvApply
import Definitions.hex_21.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RallisConvOfHypotheses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.RawLift GlobalTheory.RawLift.Assembled

theorem GlobalTheory.RawLift.Assembled.rallisConv_of_siegelWeil : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.WeilSiegelFormulaUnitary →
    ∀ D : D7, GlobalTheory.RawLift.RallisConv D := by sorry
