-- Prove2me | Theorems.hex_b5.hex_24.Thm_UpperTheory_BaseChangeIdentities_bcAt
-- name    : UpperTheory.BaseChangeIdentities.bcAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:06:54.145487+00:00
-- url     : https://prove2.me/theorems/b5246b44-08e5-50e6-aa47-01a8104f44f4
-- title:
--   Base Change Identities: bc At
-- statement:
--   The Base Change Identities construction uses the bc At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/NarrowCondition.lean#L180-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/NarrowCondition.lean#L180-L203

import Definitions.hex_db.hex_32.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowSpeh
import Definitions.hex_72.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_BaseChangeDefiniteOfCmDatumRecLaws
import Definitions.hex_8d.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_DiscreteSpectrumUnitarityOfKnownTheorems
import Definitions.hex_44.hex_39.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowCondition
import Theorems.hex_ba.hex_7b.Thm_PositivityTheory_Rg_Rs_Re_bcAt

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

theorem UpperTheory.BaseChangeIdentities.bcAt (B : NBC A) (rc : RecMap A) (hNT : DefiniteN)
    (hMW : DiscCsd H.E)
    (hP : RecProd rc) (hS : RecSpeh rc) (hSat : RecSatake rc) (hC : CuspRead rc) (hU : UnitaryRead B rc) :
    GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeDistinctness.BaseChangeDefinite_at B := by sorry
