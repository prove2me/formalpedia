-- Prove2me | Theorems.hex_93.hex_aa.Thm_GlobalTheory_FirstOrderValue_comp_prod_ofFn
-- name    : GlobalTheory.FirstOrderValue.comp_prod_ofFn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:10:55.581774+00:00
-- url     : https://prove2.me/theorems/93aaca50-d07f-5cb0-8de9-3b8231dec6f1
-- title:
--   First Order Value: comp prod of Fn
-- statement:
--   The First Order Value construction uses the comp prod of Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompProdOfFn.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompProdOfFn.lean#L35-L39

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_18.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SndSectionValueTranslateProdFirstOrderLinear
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
import Definitions.hex_c2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompProdOfFn
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LogKS Formalism.L2.Pj
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FirstOrderValue

theorem GlobalTheory.FirstOrderValue.comp_prod_ofFn {C : Type*} [Category C] [CartesianMonoidalCategory C] {M A B : C} [MonObj M]
    (k : A ⟶ B) : ∀ {m : ℕ} (u : Fin m → (B ⟶ M)), k ≫ (List.ofFn u).prod = (List.ofFn fun i => k ≫ u i).prod
  := by sorry
