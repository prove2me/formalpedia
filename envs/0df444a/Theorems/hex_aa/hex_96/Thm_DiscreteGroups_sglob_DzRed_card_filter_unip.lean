-- Prove2me | Theorems.hex_aa.hex_96.Thm_DiscreteGroups_sglob_DzRed_card_filter_unip
-- name    : DiscreteGroups.sglob.DzRed.card_filter_unip
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:49:26.94812+00:00
-- url     : https://prove2.me/theorems/aa96399c-5db7-5f85-b121-d2153f29181f
-- title:
--   Dz Red: card filter unip
-- statement:
--   The Dz Red construction uses the card filter unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedInt.lean#L133-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedInt.lean#L133-L142

import Mathlib
import Definitions.hex_3c.hex_81.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoKO
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_16.hex_11.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedInt
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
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
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocLanglands
open scoped Pointwise
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
local notation "NK₁[" k ", " m "]" =>
  ((unipB k (Fin m) : Set (GL (Fin m) k)) * (KOne k (Fin m) : Set (GL (Fin m) k)))
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]

theorem DiscreteGroups.sglob.DzRed.card_filter_unip {m : ℕ} (c : Gn g m)
    [DecidablePred fun κ : Gn g m => c * κ⁻¹ ∈ unipB (ZMod g) (Fin m)] :
    (Finset.univ.filter fun κ : Gn g m => c * κ⁻¹ ∈ unipB (ZMod g) (Fin m)).card =
      Nat.card (unipB (ZMod g) (Fin m)) := by sorry
