-- Prove2me | Theorems.hex_8f.hex_25.Thm_Formalism_L2_Rows_RowSideDetermined_columns_function_at_subspaces
-- name    : Formalism.L2.Rows.RowSideDetermined.columns_function_at_subspaces
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:45:36.926606+00:00
-- url     : https://prove2.me/theorems/8f25e6f4-aeb9-52bb-b212-317dac5aa8d1
-- title:
--   Row Side Determined: columns function at subspaces
-- statement:
--   The Row Side Determined construction uses the columns function at subspaces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/ColumnsFunctionAtSubspaces.lean#L102-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/ColumnsFunctionAtSubspaces.lean#L102-L103

import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_PairingConditionOfInverseMatrixIdentity
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_eb.hex_62.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPinD
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Rows
open Formalism.L2.DIV Formalism.L2.Indef
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC}
attribute [instance] RowSideFamily.grp RowSideFamily.fin
variable {ex : Extra D L hT Gi Gl Kc Y cX}

theorem Formalism.L2.Rows.RowSideDetermined.columns_function_at_subspaces {T : TiedDataSK ex} {P : RowSideFamily ex} (h : RowSideDetermined T P) : h.columnsOfSubspaces P.Zs = P.Dc := by sorry
