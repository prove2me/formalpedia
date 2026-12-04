-- Prove2me | Theorems.hex_7b.hex_83.Thm_P2M_GlobalTheory_Mem_Top_RowT_bar__fb9922562022
-- name    : P2M_GlobalTheory_Mem_Top_RowT_bar__fb9922562022
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:17:28.95924+00:00
-- url     : https://prove2.me/theorems/7b83ddf1-3856-52fb-8f56-d14bfc510666
-- title:
--   P2 M Global Theory Mem Top Row T bar  fb9922562022: P2 M Global Theory Mem Top Row T bar  fb9922562022
-- statement:
--   The P2 M Global Theory Mem Top Row T bar  fb9922562022 construction uses the P2 M Global Theory Mem Top Row T bar  fb9922562022 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EtaJUntw.lean#L469-L469
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EtaJUntw.lean#L469-L469

import Mathlib
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_6a.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EtaJUntw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.Mem NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [instance] RowT.grp RowT.fin RowT.alg
open GlobalTheory.Mem.Top.RowT
variable {D : D7} {fr : CharFrame D} {xi : D.what₂.Tup → HChar D.host.E} (r : RowT D fr xi)

theorem P2M_GlobalTheory_Mem_Top_RowT_bar__fb9922562022 : BarTie r.fw₀ := by sorry

alias «GlobalTheory».«Mem».«Top».«RowT».«bar₀» := P2M_GlobalTheory_Mem_Top_RowT_bar__fb9922562022
