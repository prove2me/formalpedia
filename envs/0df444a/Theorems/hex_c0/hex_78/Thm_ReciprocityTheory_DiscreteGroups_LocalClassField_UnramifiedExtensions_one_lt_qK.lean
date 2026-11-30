-- Prove2me | Theorems.hex_c0.hex_78.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_one_lt_qK
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.UnramifiedExtensions.one_lt_qK
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:27:02.746266+00:00
-- url     : https://prove2.me/theorems/c0789952-04f7-4e29-b274-fe131f0cd490
-- title:
--   Unramified Extensions: one lt q K
-- statement:
--   The Unramified Extensions construction uses the one lt q K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/NormSubEqOneOfPowEqOne.lean#L117-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/NormSubEqOneOfPowEqOne.lean#L117-L121

import Definitions.hex_77.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrDefs
import Definitions.hex_0a.hex_93.Def_Lemmata_PadicNatCastNorm_NormNatCastOfNotDvd
import Definitions.hex_28.hex_bb.Def_Lemmata_FirstBlockLemmaC_Imports
import Definitions.hex_3d.hex_b5.Def_Lemmata_FirstBlockLemmaD_Imports
import Definitions.hex_10.hex_98.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormSubEqOneOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.UnramifiedExtensions
open _root_.Neutral.B1 ReciprocityTheory.DiscreteGroups.LocalClassField
variable {p : ℕ} [Fact p.Prime]

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.UnramifiedExtensions.one_lt_qK (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (hK : FiniteDimensional ℚ_[p] K) :
    1 < qK p K := by sorry
