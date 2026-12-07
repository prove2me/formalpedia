-- Prove2me | Theorems.hex_6d.hex_e9.Thm_GlobalTheory_SlabFinVol_scal_mul_comm
-- name    : GlobalTheory.SlabFinVol.scal_mul_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T20:54:31.294622+00:00
-- url     : https://prove2.me/theorems/6de9ef8f-a94a-554f-9bb3-28861f27c023
-- title:
--   Slab Fin Vol: scal mul comm
-- statement:
--   The Slab Fin Vol construction uses the scal mul comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CovolumeUnitDetNormSlabLatticeAutLtTop.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CovolumeUnitDetNormSlabLatticeAutLtTop.lean#L47-L50

import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_c0.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_BorelGL
import Definitions.hex_73.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_LatticeIdealNonzero
import Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidue
import Definitions.hex_83.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeSiegelStep
import Definitions.hex_7d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanTraceFormDualLattice
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapInfiniteGLHaarMeasureMulLeft
import Definitions.hex_b6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CovolumeUnitDetNormSlabLatticeAutLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.SlabFinVol
open GlobalTheory.FlagMeas GlobalTheory.MeanDual
variable (E : Type) [Field E] [NumberField E] (j : ℕ)

theorem GlobalTheory.SlabFinVol.scal_mul_comm (r : ℝ) (δ x : MatInf E j) : scal E j r * (δ * x) = δ * (scal E j r * x) := by sorry
