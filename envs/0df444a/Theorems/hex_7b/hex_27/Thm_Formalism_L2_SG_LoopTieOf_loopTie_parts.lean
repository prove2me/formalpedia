-- Prove2me | Theorems.hex_7b.hex_27.Thm_Formalism_L2_SG_LoopTieOf_loopTie_parts
-- name    : Formalism.L2.SG.LoopTieOf.loopTie_parts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:47:38.974642+00:00
-- url     : https://prove2.me/theorems/7b27f475-e224-559f-8b3e-cdddac33bce8
-- title:
--   Loop Tie Of: loop Tie parts
-- statement:
--   The Loop Tie Of construction uses the loop Tie parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LoopTieOf.lean#L554-L560
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LoopTieOf.lean#L554-L560

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory

theorem Formalism.L2.SG.LoopTieOf.loopTie_parts {D : D7} {large₂ : SizeData₂ D} {T : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ}
    (L : LoopTie D large₂ T u u' C1) :
    ∃ (R : LoopRowsDat D T u u') (B : LoopLocDat D large₂ u u' C1) (M : LoopTermDat D large₂ T u u' C1 B),
      loopTieOfParts R B M = L := by sorry
