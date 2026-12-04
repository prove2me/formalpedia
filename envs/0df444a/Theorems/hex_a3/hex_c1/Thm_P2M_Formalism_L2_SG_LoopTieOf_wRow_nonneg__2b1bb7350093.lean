-- Prove2me | Theorems.hex_a3.hex_c1.Thm_P2M_Formalism_L2_SG_LoopTieOf_wRow_nonneg__2b1bb7350093
-- name    : P2M_Formalism_L2_SG_LoopTieOf_wRow_nonneg__2b1bb7350093
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:46:56.81431+00:00
-- url     : https://prove2.me/theorems/a3c1b252-0220-53ed-ac5c-8406e42418b2
-- title:
--   P2 M Formalism L2 SG Loop Tie Of w Row nonneg  2b1bb7350093: P2 M Formalism L2 SG Loop Tie Of w Row nonneg  2b1bb7350093
-- statement:
--   The P2 M Formalism L2 SG Loop Tie Of w Row nonneg  2b1bb7350093 construction uses the P2 M Formalism L2 SG Loop Tie Of w Row nonneg  2b1bb7350093 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LoopTieOf.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LoopTieOf.lean#L56-L58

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

theorem P2M_Formalism_L2_SG_LoopTieOf_wRow_nonneg__2b1bb7350093 {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : Submodule (𝓞 D.host.E) (VS D).V) :
    0 ≤ wRow D F0 Λ := by sorry

alias «Formalism».«L2».«SG».«LoopTieOf».«wRow_nonneg'» := P2M_Formalism_L2_SG_LoopTieOf_wRow_nonneg__2b1bb7350093
