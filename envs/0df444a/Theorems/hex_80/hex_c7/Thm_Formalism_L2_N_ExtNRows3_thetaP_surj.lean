-- Prove2me | Theorems.hex_80.hex_c7.Thm_Formalism_L2_N_ExtNRows3_thetaP_surj
-- name    : Formalism.L2.N.ExtNRows3.thetaP_surj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:12:44.273672+00:00
-- url     : https://prove2.me/theorems/80c7b754-123b-5515-9ff5-fb99bc24ddbb
-- title:
--   Ext NRows3: theta P surj
-- statement:
--   The Ext NRows3 construction uses the theta P surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/BaseRowsEqRecordRows.lean#L75-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/BaseRowsEqRecordRows.lean#L75-L87

import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Definitions.hex_17.hex_25.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExtNRowsGen
import Definitions.hex_ad.hex_2d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_BaseRowsEqRecordRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Module
open Formalism Formalism.L2 Formalism.L2.N Formalism.L2.N.ExtNRows3
open Formalism.L2.N.ExtNRows
open Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl K Y cX}

theorem Formalism.L2.N.ExtNRows3.thetaP_surj (P : RowSideFamily ex) (h : RowsHold0_3 P)
    (hR : Formalism.L2.DIV.DivRows3 D P.A3 P.P0 P.ψ0 P.Ps P.ψs P.Zs P.S0 P.S1 ex.p0 P.C P.NuC P.I) (i : Fin D.R.m) (t : P.T)
    (hl : Function.Surjective (lPrj D P.A3.A P.P0 P.ψ0 (P.A3.fam3.toSub2 P.Zs) i t).mulVec) :
    Function.Surjective (D.what₂.thetaP (P.I.tup t) ((i : ℕ) + 1)) := by sorry
