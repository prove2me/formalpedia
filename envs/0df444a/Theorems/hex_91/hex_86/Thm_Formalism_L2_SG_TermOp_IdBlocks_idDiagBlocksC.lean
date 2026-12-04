-- Prove2me | Theorems.hex_91.hex_86.Thm_Formalism_L2_SG_TermOp_IdBlocks_idDiagBlocksC
-- name    : Formalism.L2.SG.TermOp.IdBlocks.idDiagBlocksC
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:06:54.963629+00:00
-- url     : https://prove2.me/theorems/9186e1eb-9843-5b3a-8ef9-5d15f868081d
-- title:
--   Id Blocks: id Diag Blocks C
-- statement:
--   The Id Blocks construction uses the id Diag Blocks C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdBlocks.lean#L841-L849
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdBlocks.lean#L841-L849

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
  Formalism.L2.SG.PoincareInHH.Cut

theorem Formalism.L2.SG.TermOp.IdBlocks.idDiagBlocksC (hV : VolPosC) (hI : PiIrrC) (hM : IdMeetC) (D : D7) (X : HidaSetting D) (Y : Full X)
    (u : D.what₂.Word) (hC : NeatKu X u Y.hK)
    (hFE : FundExists X u u (X.Fu u) (X.Fu u) (Y.what₂ u) (Y.what₂ u)) :
    IdDiagBlocks (X.Fu u) (Y.cs u) (Y.FN u) := by sorry
