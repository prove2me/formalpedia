-- Prove2me | Theorems.hex_bf.hex_12.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_RecCyc_cls_layer_eq_zero_iff
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc.cls_layer_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:40:12.260766+00:00
-- url     : https://prove2.me/theorems/bf12a78b-aacb-577b-b4b3-29ceb136ce91
-- title:
--   Rec Cyc: cls layer eq zero iff
-- statement:
--   The Rec Cyc construction uses the cls layer eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecCyclic.lean#L62-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/RecCyclic.lean#L62-L77

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_65.hex_06.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPair
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_09.hex_01.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclicB
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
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

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.RecCyc.cls_layer_eq_zero_iff (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L) (a : Kˣ) (χ : charGrp (GK p K))
    (hχ : ∀ g, χ.1 (Additive.ofMul g) = 0 ↔ g ∈ subG p K L) [(subG p K L).Normal] [Fintype (GalLK p K L)]
    [DiscreteTopology (GalLK p K L)] (tb : GalLK p K L → ℚ)
    (htχ : ∀ g : GK p K, (QuotientAddGroup.mk (tb (QuotientGroup.mk g)) : QZ) = χ.1 (Additive.ofMul g))
    (mb : (Fin 2 → GalLK p K L) → ℤ) (hmb : ∀ q, (mb q : ℚ) = tb (q 0) + tb (q 1) - tb (q 0 * q 1))
    (z : (layer p K L).coch.X 2) (hza : ∀ q, z.1 q = mb q • RecCyc.kToLayer p K L (Additive.ofMul a)) :
    z ∈ (layer p K L).coch.B 2 ↔ a ∈ normGrp p K L := by sorry
