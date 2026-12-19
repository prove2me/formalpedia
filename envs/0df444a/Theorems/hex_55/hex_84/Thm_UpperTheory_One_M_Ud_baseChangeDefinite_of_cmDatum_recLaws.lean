-- Prove2me | Theorems.hex_55.hex_84.Thm_UpperTheory_One_M_Ud_baseChangeDefinite_of_cmDatum_recLaws
-- name    : UpperTheory.One.M.Ud.baseChangeDefinite_of_cmDatum_recLaws
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:01:03.473615+00:00
-- url     : https://prove2.me/theorems/5584a936-7f6f-5199-a450-d382d72cf815
-- title:
--   Ud: base Change Definite of cm Datum rec Laws
-- statement:
--   The Ud construction uses the base Change Definite of cm Datum rec Laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/UnitarySphericalFixing/SatakeParameters/BaseChangeDefiniteOfCmDatumRecLaws.lean#L124-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/UnitarySphericalFixing/SatakeParameters/BaseChangeDefiniteOfCmDatumRecLaws.lean#L124-L129

import Definitions.hex_43.hex_49.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_UnitaryReadS
import Definitions.hex_ae.hex_43.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_BaseChangeDefiniteOfCmDatumRecLaws
import Theorems.hex_b6.hex_0e.Thm_GlobalTheory_DefiniteBCFrozen_baseChangeDefinite_of_cmDatum_recLaws
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_3e.hex_54.Thm_PositivityTheory_Rg_Rs_Re_baseChangeDefinite_of_cmDatum_recLaws
import Theorems.hex_b5.hex_c0.Thm_UpperTheory_BaseChangeIdentities_baseChangeDefinite_of_cmDatum_recLaws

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
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions

theorem UpperTheory.One.M.Ud.baseChangeDefinite_of_cmDatum_recLaws : ∀ (D : D7) (rc : RecMap D.naut), DefiniteN →
    DiscCsd D.host.E → RecProd rc → RecSpeh rc →
    RecSatake rc → CuspReadG rc → UnitaryReadS D.nbc rc → SphericalInertData.Conclusion1 D := by sorry
