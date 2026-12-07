-- Prove2me | Theorems.hex_ac.hex_aa.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsArtinK_eq_on_uniformiser
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.IsArtinK.eq_on_uniformiser
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:34.294215+00:00
-- url     : https://prove2.me/theorems/acaa81f0-c879-5bee-9dd1-1bf53da8be0a
-- title:
--   Is Artin K: eq on uniformiser
-- statement:
--   The Is Artin K construction uses the eq on uniformiser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecArtin.lean#L130-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecArtin.lean#L130-L142

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_ba.hex_d3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_Existence
import Definitions.hex_02.hex_a8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GabLim
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_9d.hex_29.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecArtin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.IsArtinK.eq_on_uniformiser (hK : FiniteDimensional ℚ_[p] K) {Art Art' : Kˣ →* GKab p K} (hA : IsArtinK p K Art)
    (hA' : IsArtinK p K Art') (π : Kˣ) (hπ : vK p K π = 1) : Art π = Art' π := by sorry
