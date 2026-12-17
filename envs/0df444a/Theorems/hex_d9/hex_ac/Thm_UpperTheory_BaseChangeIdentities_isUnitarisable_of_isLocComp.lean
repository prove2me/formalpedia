-- Prove2me | Theorems.hex_d9.hex_ac.Thm_UpperTheory_BaseChangeIdentities_isUnitarisable_of_isLocComp
-- name    : UpperTheory.BaseChangeIdentities.isUnitarisable_of_isLocComp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:18:04.31465+00:00
-- url     : https://prove2.me/theorems/d9acb088-e782-5c14-b16a-0c98ffa97e73
-- title:
--   Base Change Identities: is Unitarisable of is Loc Comp
-- statement:
--   The Base Change Identities construction uses the is Unitarisable of is Loc Comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/NarrowSpeh.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/NarrowSpeh.lean#L18-L28

import Definitions.hex_97.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_Narrow
import Definitions.hex_54.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_BcSpeh
import Definitions.hex_db.hex_32.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowSpeh
import Theorems.hex_37.hex_e2.Thm_GlobalTheory_BcSpehProof_isUnitarisable_of_isLocComp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_5e.hex_3b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Used_isUnitarisable_of_isLocComp_ad5679207092
import Theorems.hex_7f.hex_95.Thm_PositivityTheory_Rg_Rs_Re_isUnitarisable_of_isLocComp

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
open UpperTheory UpperTheory.BaseChangeIdentities

theorem UpperTheory.BaseChangeIdentities.isUnitarisable_of_isLocComp (H : AscComp) {E : Type} [Field E] [NumberField E]
    [IsCMField E] {a : ℕ} (ha : 1 ≤ a) (P : CuspSub E a) (hP : GlobalTheory.DiscSpec.IsNormalised P)
    (w : HeightOneSpectrum (𝓞 E)) (ρ : LocIrr w a) (hρ : P.IsLocComp w ρ) : IsUnitarisable ρ.ρ := by sorry
