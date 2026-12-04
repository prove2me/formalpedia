-- Prove2me | Theorems.hex_bc.hex_50.Thm_P2M_Formalism_L2_SG_EvalTIota_P_isUnit_det__08f6cdc1603f
-- name    : P2M_Formalism_L2_SG_EvalTIota_P_isUnit_det__08f6cdc1603f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:44:50.957661+00:00
-- url     : https://prove2.me/theorems/bc503341-c972-5516-b2d8-f9732d555764
-- title:
--   P2 M Formalism L2 SG Eval TIota P is Unit det  08f6cdc1603f: P2 M Formalism L2 SG Eval TIota P is Unit det  08f6cdc1603f
-- statement:
--   The P2 M Formalism L2 SG Eval TIota P is Unit det  08f6cdc1603f construction uses the P2 M Formalism L2 SG Eval TIota P is Unit det  08f6cdc1603f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/EvalTIota.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/EvalTIota.lean#L23-L24

import Mathlib
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_af.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasBrg
import Definitions.hex_c1.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelADef
import Definitions.hex_7b.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTIota
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Eqv Formalism.IndefR
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.EvalTIota
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_L2_SG_EvalTIota_P_isUnit_det__08f6cdc1603f (v : InfinitePlace D.host.F) : IsUnit (Pi (D := D) v).det := by sorry

alias «Formalism».«L2».«SG».«EvalTIota».«P_isUnit_det'» := P2M_Formalism_L2_SG_EvalTIota_P_isUnit_det__08f6cdc1603f
