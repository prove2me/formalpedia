-- Prove2me | Theorems.hex_d7.hex_31.Thm_GlobalTheory_Mem_SRe_colDictL_reTr
-- name    : GlobalTheory.Mem.SRe.colDictL_reTr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:16:59.557081+00:00
-- url     : https://prove2.me/theorems/d731e7b9-1671-5dfd-bbc2-922a4d1b9adc
-- title:
--   SRe: col Dict L re Tr
-- statement:
--   The SRe construction uses the col Dict L re Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ColDictLReTr.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ColDictLReTr.lean#L38-L44

import Mathlib
import Definitions.hex_99.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RedivisionStructureEq
import Definitions.hex_e6.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ColDictLReTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict Formalism.L2.Forms Formalism.L2.SG.TermOp Formalism.L2.SG.Full
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : New D)
set_option maxHeartbeats 4000000

theorem GlobalTheory.Mem.SRe.colDictL_reTr {X : HidaSetting D} {u : D.what₂.Word} {F : Forms0 D u} {F' : Forms0 (reD D Z) u} (T : Transport X u F)
    (hy : F'.cls0.y = F.cls0.y) (he : F'.val0.eY = F.val0.eY) (hK : X.LevelSubgroupCharacter) (x : Cu X u hK) :
    colDictL (reX Z X) (reTr Z T hy he) hK x = colDictL X T hK x := by sorry
