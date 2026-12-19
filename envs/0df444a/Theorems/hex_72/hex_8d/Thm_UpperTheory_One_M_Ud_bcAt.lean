-- Prove2me | Theorems.hex_72.hex_8d.Thm_UpperTheory_One_M_Ud_bcAt
-- name    : UpperTheory.One.M.Ud.bcAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:55:58.988455+00:00
-- url     : https://prove2.me/theorems/728dc431-5ef9-5edb-92c8-c959b13e5cfa
-- title:
--   Ud: bc At
-- statement:
--   The Ud construction uses the bc At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/UnitarySphericalFixing/SatakeParameters/BaseChangeDefiniteOfCmDatumRecLaws.lean#L94-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/UnitarySphericalFixing/SatakeParameters/BaseChangeDefiniteOfCmDatumRecLaws.lean#L94-L120

import Definitions.hex_43.hex_49.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_UnitaryReadS
import Definitions.hex_ae.hex_43.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_BaseChangeDefiniteOfCmDatumRecLaws
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_ba.hex_7b.Thm_PositivityTheory_Rg_Rs_Re_bcAt
import Theorems.hex_b5.hex_24.Thm_UpperTheory_BaseChangeIdentities_bcAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.DefiniteBC
open PositivityTheory.Rg.BcN UpperTheory.BaseChangeIdentities UpperTheory.Zero.LLC
open UpperTheory UpperTheory.One UpperTheory.One.M UpperTheory.One.M.Ud
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
attribute [local instance] host_isCMField
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.One.M.Ud.bcAt (B : NBC A) (rc : RecMap A) (hNT : DefiniteN)
    (hMW : DiscCsd H.E)
    (hP : RecProd rc) (hS : RecSpeh rc) (hSat : RecSatake rc) (hC : CuspReadG rc) (hU : UnitaryReadS B rc) :
    GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeDistinctness.BaseChangeDefinite_at B := by sorry
