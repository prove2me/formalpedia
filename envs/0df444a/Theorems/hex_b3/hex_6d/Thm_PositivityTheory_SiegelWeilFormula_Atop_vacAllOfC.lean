-- Prove2me | Theorems.hex_b3.hex_6d.Thm_PositivityTheory_SiegelWeilFormula_Atop_vacAllOfC
-- name    : PositivityTheory.SiegelWeilFormula.Atop.vacAllOfC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:06:33.775248+00:00
-- url     : https://prove2.me/theorems/b36dcfe3-ac55-5588-ad64-db51d58c9a95
-- title:
--   Atop: vac All Of C
-- statement:
--   The Atop construction uses the vac All Of C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FockVacuumBounds/VacAll.lean#L97-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/FockVacuumBounds/VacAll.lean#L97-L105

import Definitions.hex_27.hex_cf.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockVacuumBounds_VacCore
import Definitions.hex_f8.hex_19.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockVacuumBounds_VacLin
import Definitions.hex_02.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FockVacuumBounds_VacAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula

theorem PositivityTheory.SiegelWeilFormula.Atop.vacAllOfC : VacAllOfC := by sorry
