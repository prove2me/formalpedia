-- Prove2me | Theorems.hex_d7.hex_a3.Thm_P2M_GlobalTheory_StdHalfLat_suppAt_inv__b63de629ae57
-- name    : P2M_GlobalTheory_StdHalfLat_suppAt_inv__b63de629ae57
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:52:45.627479+00:00
-- url     : https://prove2.me/theorems/d7a38bde-38fe-5c35-9b74-3320abb442b0
-- title:
--   P2 M Global Theory Std Half Lat supp At inv  b63de629ae57: P2 M Global Theory Std Half Lat supp At inv  b63de629ae57
-- statement:
--   The P2 M Global Theory Std Half Lat supp At inv  b63de629ae57 construction uses the P2 M Global Theory Std Half Lat supp At inv  b63de629ae57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ActOMemLatOOfHat.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ActOMemLatOOfHat.lean#L59-L62

import Mathlib
import Definitions.hex_59.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowShiftEq
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_1e.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSplit
import Definitions.hex_14.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActOMemLatOOfHat
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.LastVertexInv GlobalTheory.LastVertexMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.StdHalfLat
variable {D : D7}

theorem P2M_GlobalTheory_StdHalfLat_suppAt_inv__b63de629ae57 {a : AE D} {V : HSp D} {g : GA D V} (hg : SuppAt a V g) : SuppAt a V g⁻¹ := by sorry

alias «GlobalTheory».«StdHalfLat».«suppAt_inv'» := P2M_GlobalTheory_StdHalfLat_suppAt_inv__b63de629ae57
