-- Prove2me | Theorems.hex_8c.hex_1d.Thm_GlobalTheory_Mass_RowsRawMass_main
-- name    : GlobalTheory.Mass.RowsRawMass.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T04:50:47.222966+00:00
-- url     : https://prove2.me/theorems/8c1db47f-1d2c-5207-a815-a772a90766d1
-- title:
--   Rows Raw Mass: main
-- statement:
--   The Rows Raw Mass construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsRawMassAndGenusMass.lean#L32-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsRawMassAndGenusMass.lean#L32-L46

import Mathlib
import Definitions.hex_b9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfLiftNumberGenus
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardMiddleLatticesOverGenusLatticeStatement
import Definitions.hex_de.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowBaseLatticesMemSameHermitianGenusStatement
import Definitions.hex_8a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameMiddleConjugateUnipotentStatement
import Definitions.hex_27.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularGe
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassRowLatticeOrthogonalSplitPrimeStatement
import Definitions.hex_59.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsRawMassAndGenusMass
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_1b.hex_4d.Thm_GlobalTheory_LoopC_GlueCount_main
import Theorems.hex_2f.hex_50.Thm_GlobalTheory_LoopC_RowGlue_main
import Theorems.hex_79.hex_99.Thm_GlobalTheory_LoopC_RowSplit_main
import Theorems.hex_27.hex_3d.Thm_GlobalTheory_LoopC_RowsGenus_main
import Theorems.hex_5d.hex_8b.Thm_GlobalTheory_MassOrth_main
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_Mass_CyclicDisc_main
import Theorems.hex_06.hex_6a.Thm_GlobalTheory_Mass_CyclicGenus_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_43.hex_de.Thm_GlobalTheory_Mass_GenusOrb_main
import Theorems.hex_b5.hex_7c.Thm_GlobalTheory_Mass_Hyperplane_main
import Theorems.hex_82.hex_f1.Thm_GlobalTheory_Mass_LocWitt_main
import Theorems.hex_b9.hex_4a.Thm_GlobalTheory_Mass_MaxExists_main
import Theorems.hex_ae.hex_c2.Thm_GlobalTheory_Mass_MaxFormula_main
import Theorems.hex_d5.hex_1a.Thm_GlobalTheory_Mass_MaxGenus_main
import Theorems.hex_4a.hex_47.Thm_GlobalTheory_Mass_OrbMono_main
import Theorems.hex_13.hex_38.Thm_GlobalTheory_Mass_RowEx_main
import Theorems.hex_8d.hex_c6.Thm_GlobalTheory_Mass_RowPerpMass_main
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Mass_RowPerp_main
import Theorems.hex_9a.hex_e7.Thm_GlobalTheory_Mass_SplitOver_main
import Theorems.hex_a4.hex_3a.Thm_GlobalTheory_Mass_StdMass_main
import Theorems.hex_57.hex_b9.Thm_GlobalTheory_MaxLatDet_main
import Theorems.hex_c1.hex_1b.Thm_GlobalTheory_MaxLatExpo_main
import Theorems.hex_a4.hex_db.Thm_GlobalTheory_MaxLatStruct_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_e1.hex_65.Thm_GlobalTheory_SublatCount_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.RowsRawMass
open Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Mass.RowsRawMass.main : ∀ (D : D7) (u : D.what₂.Word), UnitaryVolumeMass.stLem3L0 D u := by sorry
