-- Prove2me | Theorems.hex_a5.hex_3e.Thm_GlobalTheory_T_discreteSeries_counting_of_finite_and_bounds
-- name    : GlobalTheory.T.discreteSeries_counting_of_finite_and_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:11:49.213336+00:00
-- url     : https://prove2.me/theorems/a53eb73a-40bb-5817-a95d-6ee2c8bb6bcb
-- title:
--   T: discrete Series counting of finite and bounds
-- statement:
--   The T construction uses the discrete Series counting of finite and bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscreteSeriesCountingOfFiniteAndBoundsStatement.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscreteSeriesCountingOfFiniteAndBoundsStatement.lean#L17-L18

import Mathlib
import Definitions.hex_b9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesCountingOfFiniteAndBounds
import Definitions.hex_3d.hex_8b.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_RowsFinC
import Definitions.hex_2e.hex_c4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_CuspFrame
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_d0.hex_f0.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_PointwiseKernelBound
import Definitions.hex_eb.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_NearNonzeroTerms
import Definitions.hex_6c.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_FarTermSum
import Definitions.hex_31.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_RareFlags
import Definitions.hex_9f.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DeepSetBound
import Definitions.hex_1e.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DefiniteFiniteCount
import Definitions.hex_fa.hex_10.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_LatticeCountingTheorem
import Definitions.hex_b2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesCountingOfFiniteAndBoundsStatement
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.discreteSeries_counting_of_finite_and_bounds : (∀ (B : RowsAut) (Cg : ℝ) (n₀ : ℕ) (d : InfinitePlace B.I.F → ℝ) (p q : ℕ) (b : ℝ), 8 ≤ n₀ → CountHyp B Cg n₀ d p q b → FiniteDimensional ℂ (B.I.eHom B.σs B.μf B.fund B.R B.Re)) → GlobalTheory.FlagMeas.FlagMeasureBound → GlobalTheory.Deep.PtBound → GlobalTheory.IndefiniteRowSideFullHecke.NearNonzeroTerms.NearModerate → GlobalTheory.IndefiniteRowSideFullHecke.FarTermsModerate.FarModerate → GlobalTheory.IndefiniteRowSideFullHecke.RareFlags.FlagRare → GlobalTheory.IndefiniteRowSideFullHecke.DeepSet.DeepBound → GlobalTheory.IndefiniteRowSideFullHecke.LatticeCountingTheorem.CountingTheorem := by sorry
