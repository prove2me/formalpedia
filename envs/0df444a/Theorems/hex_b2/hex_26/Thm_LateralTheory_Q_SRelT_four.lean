-- Prove2me | Theorems.hex_b2.hex_26.Thm_LateralTheory_Q_SRelT_four
-- name    : LateralTheory.Q.SRelT.four
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:58:12.923446+00:00
-- url     : https://prove2.me/theorems/b226490d-3f04-52d3-9ca1-80f0535f8833
-- title:
--   SRel T: four
-- statement:
--   The SRel T construction uses the four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SRelTPf.lean#L125-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SRelTPf.lean#L125-L145

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_4a.hex_42.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SZcTPf
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
import Definitions.hex_35.hex_84.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SRelTPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.Q LateralTheory.Q.SRelT
open UpperTheory.V.ZK
open CategoryTheory Limits groupHomology
variable {k G : Type} [CommRing k] [Group G]

theorem LateralTheory.Q.SRelT.four (A W : Rep k G) (i : A ⟶ W) (T : W ⟶ W) (s : W ⟶ A) (w1 : i ≫ T = 0) (w2 : T ≫ s = 0)
    (hi : Function.Injective i.hom) (hs : Function.Surjective s.hom)
    (e1 : ∀ x, T.hom x = 0 → ∃ y, i.hom y = x) (e2 : ∀ x, s.hom x = 0 → ∃ y, T.hom y = x) :
    (∀ a b, Gen (groupHomology W 1) a → Gen (groupHomology W 0) b → Gen (groupHomology A 1) (a + b)) ∧
    ∀ n a b c, Gen (groupHomology W (n + 2)) a → Gen (groupHomology W (n + 1)) b → Gen (groupHomology A n) c →
      Gen (groupHomology A (n + 2)) (a + (b + c)) := by sorry
