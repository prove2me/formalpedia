-- Prove2me | Theorems.hex_50.hex_d2.Thm_UpperTheory_BaseChangeIdentities_discCsd_of
-- name    : UpperTheory.BaseChangeIdentities.discCsd_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:14:56.643542+00:00
-- url     : https://prove2.me/theorems/50d2495f-22de-510f-8ee1-40848b2acc7d
-- title:
--   Base Change Identities: disc Csd of
-- statement:
--   The Base Change Identities construction uses the disc Csd of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/NarrowSpeh.lean#L100-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/NarrowSpeh.lean#L100-L118

import Definitions.hex_97.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_Narrow
import Definitions.hex_54.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_BcSpeh
import Definitions.hex_db.hex_32.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowSpeh
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DefiniteBC GlobalTheory.BcSpeh GlobalTheory.BcSpehProof
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcN
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.DiscreteSpectrumCM
open UpperTheory UpperTheory.BaseChangeIdentities

theorem UpperTheory.BaseChangeIdentities.discCsd_of : AscComp →
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], DiscCsd E := by sorry
