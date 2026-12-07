-- Prove2me | Theorems.hex_d3.hex_61.Thm_GlobalTheory_ExportPin_Model_premises_met
-- name    : GlobalTheory.ExportPin.Model.premises_met
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:35:33.341368+00:00
-- url     : https://prove2.me/theorems/d36180b7-0328-512f-b462-8b88abe80fa0
-- title:
--   Model: premises met
-- statement:
--   The Model construction uses the premises met property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ClassSumOfPin.lean#L72-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ClassSumOfPin.lean#L72-L88

import Mathlib
import Definitions.hex_22.hex_78.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ClassSumPin
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ClassSumOfPin
import Theorems.hex_e5.hex_23.Thm_Formalism_FourierDecayAlt_P_GeometricRayBounds_nexp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_bc.hex_66.Thm_GlobalTheory_ConjReading_premises_met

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

theorem GlobalTheory.ExportPin.Model.premises_met (p : PtAt ex Csz) (w : D.what₂.places.Pl) (i : Fin D.R.m) (hw : D.what₂.muAt w ≠ D.what₂.mu0)
    (x : D.what₂.MtL (D.what₂.muTw w) ((i : ℕ) + 1)) :
    ∃ (t : p.P.T) (ht : p.P.I.tup t = D.what₂.muTw w) (c : Fin (lDim D p.P.A3.A p.P.P0 p.P.ψ0 i t) → D.what₂.LL)
      (y : Fin (Module.finrank D.what₂.LL (p.R.toRealDat.WL p.F.lv2 false i)) → D.what₂.LL)
      (n : ℕ) (a : Fin n → D.what₂.LL) (f : Fin n → FmK p.Sx ((i : ℕ) + 1)),
      x = ht ▸ p.P.I.eMt i t c ∧
      HEq (((p.P.A3.indefDown p.P.S0).θ i t).mulVec
        ((lPrj D p.P.A3.A p.P.P0 p.P.ψ0 (p.P.A3.fam3.toSub2 p.P.Zs) i t).mulVec c)) y ∧
      (p.nexp.fi i).e (∑ k, a k • (show ↥(p.Sx.A ((i : ℕ) + 1)).WK from f k).1) = jDL p.R p.F.lv2 i y := by sorry
