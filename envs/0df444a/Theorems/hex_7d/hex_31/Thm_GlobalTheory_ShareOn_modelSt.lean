-- Prove2me | Theorems.hex_7d.hex_31.Thm_GlobalTheory_ShareOn_modelSt
-- name    : GlobalTheory.ShareOn.modelSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:35:21.263044+00:00
-- url     : https://prove2.me/theorems/7d31bab6-4407-5177-9513-3e9a9470a564
-- title:
--   Share On: model St
-- statement:
--   The Share On construction uses the model St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelSt.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelSt.lean#L26-L39

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_6c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRunModel
import Definitions.hex_15.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingOfRunModel
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsCompletelyTypePrime
import Definitions.hex_61.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunWeightArch
import Definitions.hex_1e.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThreeRLtGOfParams
import Definitions.hex_98.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LevelDvdBadN
import Definitions.hex_6f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelSt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies
open GlobalTheory GlobalTheory.ShareOn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.ShareOn.modelSt : ModelSt := by sorry
