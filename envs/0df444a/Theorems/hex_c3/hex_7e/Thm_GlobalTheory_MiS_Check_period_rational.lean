-- Prove2me | Theorems.hex_c3.hex_7e.Thm_GlobalTheory_MiS_Check_period_rational
-- name    : GlobalTheory.MiS.Check.period_rational
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:56:59.34625+00:00
-- url     : https://prove2.me/theorems/c37ed67e-9efd-5176-87ab-2c4945ce6d9f
-- title:
--   Check: period rational
-- statement:
--   The Check construction uses the period rational property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/CornerCoordinateAutomatic.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/CornerCoordinateAutomatic.lean#L42-L46

import Mathlib
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CxTiesOf
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CornerCoordinateAutomatic
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mi
open GlobalTheory GlobalTheory.MiS GlobalTheory.MiS.Check
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Yd cX}

theorem GlobalTheory.MiS.Check.period_rational {P : RowSideFamily ex} (h : DcPtG P) (u : D.what₂.Word) (x : Fin (P.Dc.a (P.I.wU u)) → D.what₂.LL)
    (F : Fin ((P.A3.side3 P.Ps P.ψs P.Zs).nV P.A3.A.μ0) → D.what₂.LL) :
    D.what₂.perCol u (P.I.tup P.A3.A.μ0) (D.jN u (P.I.eNu u x))
      (P.I.jA P.A3.A.μ0 ((rV0 D P.A3.A P.Ps P.ψs P.A3.A.μ0).mulVec F)) ∈ Set.range D.what₂.embLL := by sorry
