-- Prove2me | Theorems.hex_7f.hex_29.Thm_Formalism_L2_DIV_EvTie3_pin
-- name    : Formalism.L2.DIV.EvTie3.pin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:13:36.777161+00:00
-- url     : https://prove2.me/theorems/7f293ef8-7e62-5307-86e6-30d19f9bfa2d
-- title:
--   Ev Tie3: pin
-- statement:
--   The Ev Tie3 construction uses the pin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeTied.lean#L279-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeTied.lean#L279-L292

import Mathlib
import Definitions.hex_89.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Rec
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Rows
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}

theorem Formalism.L2.DIV.EvTie3.pin {P : RowSideFamily ex} {hr : RowsHold0_3 P} {X : Formalism.L2.Col.Fields} {e : X.Tau → (X.E →+* D.what₂.LL)}
    {c : ColRec3 (fieldsLL D X e) P.A3 P.Ps P.ψs} {Sp : ∀ Zs : DefSub P.A3.fam3.amb3, SPer (c.face Zs)}
    {Zsc : DefSub P.A3.fam3.amb3 → IndefScale P.A3.fam3.base3} {C Cabs : ℝ}
    {Pt : DivisionPackageColumns (DivisionRowsColumns.split_model_to_place_model (L := L) P hr X e c Sp Zsc) C Cabs} (h : EvTie3 P hr X e c Sp Zsc Pt)
    (u : D.what₂.Word) (t : P.A3.fam3.base3.Tup) (x : Fin (ramDim c.W c.Ch c.hX (c.wd (Pt.wU u))) → D.what₂.LL)
    (F : Fin ((P.A3.side3 P.Ps P.ψs Pt.Pk.Zs).nV t) → D.what₂.LL) :
    D.what₂.embLL (colPer c.hX (c.hP t) c.Xg (c.ker t (Pt.wU u)) (c.hF t (Pt.wU u)) (c.hL t) (c.ev Pt.Pk.Zs t) x F) =
      D.what₂.perCol u (P.I.tup t) (D.jN u (Pt.eNu u x)) (P.I.jA t ((rV0 D P.A3.A P.Ps P.ψs t).mulVec F)) := by sorry
