-- Prove2me | Theorems.hex_75.hex_dd.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_urRes
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.exists_urRes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:38:06.999846+00:00
-- url     : https://prove2.me/theorems/75dd2f4a-78da-55be-8e0c-5a1d4c716c86
-- title:
--   Local Class Field: exists ur Res
-- statement:
--   The Local Class Field construction uses the exists ur Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/InvRes.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/InvRes.lean#L86-L91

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

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.exists_urRes (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) :
    ∃ P : Pair (urT p K) (urT p L), (∀ σ : GK p L, P.φ (QuotientGroup.mk σ) = QuotientGroup.mk (resGK h σ)) ∧
      (∀ x, (P.u x).1 = x.1) ∧
      ∀ n x, (resPair h).hom.H n ((layerInf p K (MaximalUnramifiedExtension p K)).hom.H n x) =
        (layerInf p L (MaximalUnramifiedExtension p L)).hom.H n (P.hom.H n x) := by sorry
