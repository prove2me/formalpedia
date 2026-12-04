-- Prove2me | Theorems.hex_ae.hex_73.Thm_GlobalTheory_Mem_SRe_colDictIsom_reTr
-- name    : GlobalTheory.Mem.SRe.colDictIsom_reTr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:12:36.47672+00:00
-- url     : https://prove2.me/theorems/ae73f61d-808f-5dcb-b188-04fda83f45f4
-- title:
--   SRe: col Dict Isom re Tr
-- statement:
--   The SRe construction uses the col Dict Isom re Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ColDictIsomReTr.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ColDictIsomReTr.lean#L70-L72

import Mathlib
import Definitions.hex_e6.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameDegreeZeroFormsSelf
import Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ECure
import Definitions.hex_09.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ColDictIsomReTr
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
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict Formalism.L2.SG.RowDict Formalism.L2.Forms Formalism.L2.SG.TermOp Formalism.L2.SG.Full
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : New D)
set_option maxHeartbeats 4000000
variable {X : HidaSetting D} {u : D.what₂.Word} {F : Forms0 D u} {F' : Forms0 (reD D Z) u} (T : Transport X u F)
    (hy : F'.cls0.y = F.cls0.y) (he : F'.val0.eY = F.val0.eY) (Y : Full X)
set_option maxHeartbeats 4000000

theorem GlobalTheory.Mem.SRe.colDictIsom_reTr (hF : FinX Y) (hF' : FinX (reY Z Y)) (h : ColDictIsom X T Y.hK (Y.cs u) (hF.shInj u)) :
    ColDictIsom (reX Z X) (reTr Z T hy he) (reY Z Y).hK ((reY Z Y).cs u) (hF'.shInj u) := by sorry
