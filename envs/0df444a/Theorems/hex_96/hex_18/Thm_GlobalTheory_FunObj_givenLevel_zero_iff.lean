-- Prove2me | Theorems.hex_96.hex_18.Thm_GlobalTheory_FunObj_givenLevel_zero_iff
-- name    : GlobalTheory.FunObj.givenLevel_zero_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:02:06.441375+00:00
-- url     : https://prove2.me/theorems/9618ea7e-5cd5-5268-8730-8c48108f9c45
-- title:
--   Fun Obj: given Level zero iff
-- statement:
--   The Fun Obj construction uses the given Level zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridRowLevelZeroInfUnitaryEqDatumLevel.lean#L150-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridRowLevelZeroInfUnitaryEqDatumLevel.lean#L150-L154

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_cc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemGLintOfEntries
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_20.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeStabilizerOfLocalIntegralInBasisStatement
import Definitions.hex_81.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGLConjPlaceOfSelfDualBaseFrameStatement
import Definitions.hex_2b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStabilizerReductionEqLocalReductionStatement
import Definitions.hex_3e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGridBlockCongruenceTypePrimeDescriptionStatement
import Definitions.hex_eb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGridBlockCongruenceOffTypePrimeDescriptionStatement
import Definitions.hex_08.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridRowLevelZeroInfUnitaryEqDatumLevel
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.FunObj
variable {D : D7}

theorem GlobalTheory.FunObj.givenLevel_zero_iff {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) (t : T) (w : Pl D.host.E) (k : ℕ)
    (hk : 1 ≤ k) (g : GL (Fin ((locGrid G t w).rank (0, k))) (Kw w)) :
    g ∈ givenLevel G t w (0, k) ↔ g ∈ (stepGroup L t w k).map (reGL (ixFin G t w k)).toMonoidHom := by sorry
