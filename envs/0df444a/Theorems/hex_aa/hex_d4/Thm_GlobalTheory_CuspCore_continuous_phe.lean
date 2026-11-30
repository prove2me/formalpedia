-- Prove2me | Theorems.hex_aa.hex_d4.Thm_GlobalTheory_CuspCore_continuous_phe
-- name    : GlobalTheory.CuspCore.continuous_phe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:39:27.116301+00:00
-- url     : https://prove2.me/theorems/aad467dd-ac5c-568b-b5fe-1b260d46647f
-- title:
--   Cusp Core: continuous phe
-- statement:
--   The Cusp Core construction uses the continuous phe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CuspidalOfUnipotentFibreIntegralsVanish.lean#L95-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CuspidalOfUnipotentFibreIntegralsVanish.lean#L95-L110

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_f1.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsAutIdemElementary
import Definitions.hex_82.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtAeEqContRep
import Definitions.hex_18.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrablePhStatement
import Definitions.hex_e9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealUnipotentRadicalEmbedsAdelicRadicalStatement
import Definitions.hex_c0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilIntegralVanishingOfFibreIntegralsStatement
import Definitions.hex_75.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ReproducingFormulaDiscreteSeriesTestGrowthStatement
import Definitions.hex_20.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeBoundedBelowUnipotentRaStatement
import Definitions.hex_05.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CuspidalOfUnipotentFibreIntegralsVanish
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
open GlobalTheory GlobalTheory.CuspCore

theorem GlobalTheory.CuspCore.continuous_phe (B : RowsAut) (d : InfinitePlace B.I.F → ℝ) (hd : IsDSData B d) : Continuous (phe B d) := by sorry
