-- Prove2me | Theorems.hex_b5.hex_c0.Thm_UpperTheory_BaseChangeIdentities_baseChangeDefinite_of_cmDatum_recLaws
-- name    : UpperTheory.BaseChangeIdentities.baseChangeDefinite_of_cmDatum_recLaws
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:13:23.064876+00:00
-- url     : https://prove2.me/theorems/b5c022a2-678e-54c3-80a6-85bb36b4f94d
-- title:
--   Base Change Identities: base Change Definite of cm Datum rec Laws
-- statement:
--   The Base Change Identities construction uses the base Change Definite of cm Datum rec Laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/NarrowCondition.lean#L209-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/NarrowCondition.lean#L209-L214

import Definitions.hex_db.hex_32.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowSpeh
import Definitions.hex_72.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_BaseChangeDefiniteOfCmDatumRecLaws
import Definitions.hex_8d.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_DiscreteSpectrumUnitarityOfKnownTheorems
import Definitions.hex_44.hex_39.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowCondition
import Theorems.hex_b6.hex_0e.Thm_GlobalTheory_DefiniteBCFrozen_baseChangeDefinite_of_cmDatum_recLaws
import Theorems.hex_3e.hex_54.Thm_PositivityTheory_Rg_Rs_Re_baseChangeDefinite_of_cmDatum_recLaws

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
open PositivityTheory.Rg.BcN
open UpperTheory UpperTheory.BaseChangeIdentities
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
attribute [local instance] host_isCMField
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions

theorem UpperTheory.BaseChangeIdentities.baseChangeDefinite_of_cmDatum_recLaws : ∀ (D : D7) (rc : RecMap D.naut), DefiniteN →
    DiscCsd D.host.E → RecProd rc → RecSpeh rc →
    RecSatake rc → CuspRead rc → UnitaryRead D.nbc rc → SphericalInertData.Conclusion1 D := by sorry
