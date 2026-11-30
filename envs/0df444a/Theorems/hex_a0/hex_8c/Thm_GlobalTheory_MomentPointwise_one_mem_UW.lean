-- Prove2me | Theorems.hex_a0.hex_8c.Thm_GlobalTheory_MomentPointwise_one_mem_UW
-- name    : GlobalTheory.MomentPointwise.one_mem_UW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:56:26.654429+00:00
-- url     : https://prove2.me/theorems/a08c0685-cca3-5d10-9ab6-d502e02e1d69
-- title:
--   Moment Pointwise: one mem UW
-- statement:
--   The Moment Pointwise construction uses the one mem UW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselCayleySideBound.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselCayleySideBound.lean#L47-L50

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_f1.hex_5f.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorAbsoluteOfExplicit
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_4f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionExpandMatrixUnitsStatement
import Definitions.hex_98.hex_87.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLieUnitaryElementSimpleRootStatement
import Definitions.hex_00.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasicStatement
import Definitions.hex_f9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrechetContinuousContinuousOnOrbitHasDerivAtStatement
import Definitions.hex_3e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothMapsClosureStatement
import Definitions.hex_ae.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCayleySideBound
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
noncomputable section
open GlobalTheory GlobalTheory.MomentPointwise

theorem GlobalTheory.MomentPointwise.one_mem_UW (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) : (1 : Mx k r) ∈ Formalism.QuantumDeterminants.UWset k r z := by sorry
