-- Prove2me | Theorems.hex_a4.hex_d3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_res_ur
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.exists_res_ur
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:37:34.357601+00:00
-- url     : https://prove2.me/theorems/a4d39256-a953-523f-bfa4-28d747d097de
-- title:
--   Local Class Field: exists res ur
-- statement:
--   The Local Class Field construction uses the exists res ur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/InvRes.lean#L137-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/InvRes.lean#L137-L142

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Definitions.hex_01.hex_02.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InvRes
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

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.exists_res_ur (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L)
    (x : (urT p K).H 2) : ∃ y : (urT p L).H 2,
      (resPair h).hom.H 2 ((layerInf p K (MaximalUnramifiedExtension p K)).hom.H 2 x) = (layerInf p L (MaximalUnramifiedExtension p L)).hom.H 2 y ∧
      invUr p L y = degLK p K L • invUr p K x := by sorry
