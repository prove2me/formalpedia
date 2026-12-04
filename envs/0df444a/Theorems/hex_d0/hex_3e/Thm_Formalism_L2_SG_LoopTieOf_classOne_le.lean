-- Prove2me | Theorems.hex_d0.hex_3e.Thm_Formalism_L2_SG_LoopTieOf_classOne_le
-- name    : Formalism.L2.SG.LoopTieOf.classOne_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:31:56.427587+00:00
-- url     : https://prove2.me/theorems/d03e23f8-0fe1-5018-92f2-46d17b778a59
-- title:
--   Loop Tie Of: class One le
-- statement:
--   The Loop Tie Of construction uses the class One le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LoopTieOf.lean#L281-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LoopTieOf.lean#L281-L286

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
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}

theorem Formalism.L2.SG.LoopTieOf.classOne_le (T : TermTie D) (hJ : JtPin hF hI T) (hW : WRowPin hF hI T) (hC : FibreCount Y)
    {large₂ : SizeData₂ D} {u u' : D.what₂.Word} {C1 : ℝ} (L : LoopTie D large₂ T u u' C1) (C : ℝ)
    (h1 : Formalism.MainNotions.BridgeLemma.RowsOne T L C) :
    Formalism.L2.SG.RowsOther.ampSum (Y.tO u u') ((Y.tO u u').nsc (Y.tO u u').genSet) ≤
      massRows D L.F0 L.what₂ * dimPi (hc := D.hcW) u * (Formalism.MainNotions.BridgeLemma.oneB D large₂ C * Formalism.MainNotions.BridgeLemma.rDD D u') := by sorry
