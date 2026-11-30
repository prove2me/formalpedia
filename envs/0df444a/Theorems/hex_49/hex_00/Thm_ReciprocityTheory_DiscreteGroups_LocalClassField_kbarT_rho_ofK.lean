-- Prove2me | Theorems.hex_49.hex_00.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_kbarT_rho_ofK
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.kbarT_rho_ofK
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:10:41.233156+00:00
-- url     : https://prove2.me/theorems/49007d9e-5c94-49cf-b7e8-fc317d149bcd
-- title:
--   Local Class Field: kbar T rho of K
-- statement:
--   The Local Class Field construction uses the kbar T rho of K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecPairA.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecPairA.lean#L12-L13

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_72.hex_5f.Def_ReciprocityTheory_GroupCohomology_ComapZeroCoboundariesEqBot
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_3e.hex_fe.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairA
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
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.kbarT_rho_ofK (g : GK p K) (a : Additive Kˣ) : (kbarT p K).rho g (ofK p K a) = ofK p K a := by sorry
