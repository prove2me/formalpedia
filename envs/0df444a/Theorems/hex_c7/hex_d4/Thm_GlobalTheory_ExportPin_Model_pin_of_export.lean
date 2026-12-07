-- Prove2me | Theorems.hex_c7.hex_d4.Thm_GlobalTheory_ExportPin_Model_pin_of_export
-- name    : GlobalTheory.ExportPin.Model.pin_of_export
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:32:15.283401+00:00
-- url     : https://prove2.me/theorems/c7d4b950-c5ce-54b7-950f-26fbc8e8ff0d
-- title:
--   Model: pin of export
-- statement:
--   The Model construction uses the pin of export property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ClassSumOfPin.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ClassSumOfPin.lean#L22-L36

import Mathlib
import Definitions.hex_22.hex_78.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ClassSumPin
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ClassSumOfPin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.FWT Formalism.IndefR.NX Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.BigTop
open GlobalTheory GlobalTheory.ExportPin GlobalTheory.ExportPin.Model
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.ExportPin.Model.pin_of_export (p : PtAt ex Csz) (hE : p.ExportRow)
    (hD : DivRows3 D p.P.A3 p.P.P0 p.P.ψ0 p.P.Ps p.P.ψs p.P.Zs p.P.S0 p.P.S1 ex.p0 p.P.C p.P.NuC p.P.I) :
    ClassSumPin p := by sorry
