-- Prove2me | Theorems.hex_5d.hex_aa.Thm_Formalism_L2_SG_Pf_FibreCounting_fibreCount_of
-- name    : Formalism.L2.SG.Pf.FibreCounting.fibreCount_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:46:51.24063+00:00
-- url     : https://prove2.me/theorems/5daa9dd8-528d-577f-96a0-52a19aa54159
-- title:
--   Fibre Counting: fibre Count of
-- statement:
--   The Fibre Counting construction uses the fibre Count of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/SubMemOfIndQ.lean#L213-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/SubMemOfIndQ.lean#L213-L237

import Mathlib
import Definitions.hex_5a.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FibreCounting
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}

theorem Formalism.L2.SG.Pf.FibreCounting.fibreCount_of {Y : Full X} (hR : RowFree Y) : Formalism.L2.SG.LoopTieOf.FibreCount Y := by sorry
