-- Prove2me | Theorems.hex_d2.hex_02.Thm_GlobalTheory_CapStepCol_norm_sign
-- name    : GlobalTheory.CapStepCol.norm_sign
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:38:33.094906+00:00
-- url     : https://prove2.me/theorems/d202e433-6b7e-5750-a096-20d1e7f0662d
-- title:
--   Cap Step Col: norm sign
-- statement:
--   The Cap Step Col construction uses the norm sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuantumMinorColumnExpansionUnderLinearMap.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuantumMinorColumnExpansionUnderLinearMap.lean#L25-L27

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_0a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExponentialFirstColumn_FirstColumnSplitBijective
import Definitions.hex_14.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorColumnExpansionUnderLinearMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CapStepCol

theorem GlobalTheory.CapStepCol.norm_sign {t : ℕ} (τ : Equiv.Perm (Fin t)) :
    ‖(((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ)‖ = 1 := by sorry
