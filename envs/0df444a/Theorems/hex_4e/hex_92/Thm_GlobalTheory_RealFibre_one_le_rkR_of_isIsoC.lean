-- Prove2me | Theorems.hex_4e.hex_92.Thm_GlobalTheory_RealFibre_one_le_rkR_of_isIsoC
-- name    : GlobalTheory.RealFibre.one_le_rkR_of_isIsoC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:36:04.340276+00:00
-- url     : https://prove2.me/theorems/4e92cc89-db7e-53ad-a400-ecaf02fe1049
-- title:
--   Real Fibre: one le rk R of is Iso C
-- statement:
--   The Real Fibre construction uses the one le rk R of is Iso C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralDiscreteSeriesUnipotentVanishes.lean#L30-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralDiscreteSeriesUnipotentVanishes.lean#L30-L53

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_5f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmoothCompactSupportFixLowestKType
import Definitions.hex_bd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepFormalDegreeBoundStatement
import Definitions.hex_2b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralDiscreteSeriesUnipotentVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.RealFibre

theorem GlobalTheory.RealFibre.one_le_rkR_of_isIsoC {n : ℕ} {ε : Fin n → Bool} {W : Submodule ℂ (Fin n → ℂ)} (hW : IsIsoC ε W) :
    1 ≤ rkR ε := by sorry
