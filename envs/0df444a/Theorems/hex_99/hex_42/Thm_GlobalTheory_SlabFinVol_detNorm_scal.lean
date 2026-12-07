-- Prove2me | Theorems.hex_99.hex_42.Thm_GlobalTheory_SlabFinVol_detNorm_scal
-- name    : GlobalTheory.SlabFinVol.detNorm_scal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T20:57:07.171644+00:00
-- url     : https://prove2.me/theorems/994254ef-e5c4-536d-8253-7350dcea71e1
-- title:
--   Slab Fin Vol: det Norm scal
-- statement:
--   The Slab Fin Vol construction uses the det Norm scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CovolumeUnitDetNormSlabLatticeAutLtTop.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CovolumeUnitDetNormSlabLatticeAutLtTop.lean#L52-L58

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
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_DetSlab_detNorm_scal
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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

theorem GlobalTheory.SlabFinVol.detNorm_scal (r : ℝ) (hr : 0 < r) :
    detNorm E j (scal E j r) = (r ^ (2 * j)) ^ Fintype.card (InfinitePlace E) := by sorry
