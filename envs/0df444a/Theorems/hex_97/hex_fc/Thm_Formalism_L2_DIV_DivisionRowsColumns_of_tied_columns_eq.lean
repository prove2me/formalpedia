-- Prove2me | Theorems.hex_97.hex_fc.Thm_Formalism_L2_DIV_DivisionRowsColumns_of_tied_columns_eq
-- name    : Formalism.L2.DIV.DivisionRowsColumns.of_tied_columns_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:31.576668+00:00
-- url     : https://prove2.me/theorems/97fc2e78-d906-5fb7-9bff-7cdff88858b9
-- title:
--   Division Rows Columns: of tied columns eq
-- statement:
--   The Division Rows Columns construction uses the of tied columns eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeTied.lean#L264-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeTied.lean#L264-L269

import Mathlib
import Definitions.hex_89.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Rec
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
import Theorems.hex_ec.hex_35.Thm_Formalism_MainNotions_S_ArithAx_toF
import Theorems.hex_07.hex_8b.Thm_Formalism_MainNotions_WeightFamilies_AdmFK_toF
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_WeightFamilies_MeanLogSupLowerBoundFamilyGivenPolynomial_toF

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

theorem Formalism.L2.DIV.DivisionRowsColumns.of_tied_columns_eq (P : RowSideFamily ex) (hr : RowsHold0_3 P) (X : Formalism.L2.Col.Fields) (e : X.Tau → (X.E →+* D.what₂.LL))
    (c : ColRec3 (fieldsLL D X e) P.A3 P.Ps P.ψs) (Sp : ∀ Zs : DefSub P.A3.fam3.amb3, SPer (c.face Zs))
    (Zsc : DefSub P.A3.fam3.amb3 → IndefScale P.A3.fam3.base3) (h : ColTie3 P X e c Sp) :
    ((DivisionRowsColumns.split_model_to_place_model (L := L) P hr X e c Sp Zsc).toF.fc P.Zs).Dc = P.Dc ∧
      HEq ((DivisionRowsColumns.split_model_to_place_model (L := L) P hr X e c Sp Zsc).toF.fc P.Zs).Sp P.Sp := by sorry
