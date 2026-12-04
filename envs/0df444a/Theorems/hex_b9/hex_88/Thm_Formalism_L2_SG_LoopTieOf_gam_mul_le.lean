-- Prove2me | Theorems.hex_b9.hex_88.Thm_Formalism_L2_SG_LoopTieOf_gam_mul_le
-- name    : Formalism.L2.SG.LoopTieOf.gam_mul_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:31:58.531733+00:00
-- url     : https://prove2.me/theorems/b988fa36-11e6-58b0-a77f-7a016c95bc7a
-- title:
--   Loop Tie Of: gam mul le
-- statement:
--   The Loop Tie Of construction uses the gam mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LoopTieOf.lean#L294-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LoopTieOf.lean#L294-L301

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

theorem Formalism.L2.SG.LoopTieOf.gam_mul_le (hG : GamPin Y) {large₂ : SizeData₂ D} {T : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ}
    (L : LoopTie D large₂ T u u' C1) (hFo : UnitaryVolumeMass.FormAt D u) {a B : ℝ}
    (h : a ≤ massRows D L.F0 L.what₂ * dimPi (hc := D.hcW) u * B) :
    (Y.tO u u').Gam1 * a ≤ (D.duS u : ℝ) * B := by sorry
