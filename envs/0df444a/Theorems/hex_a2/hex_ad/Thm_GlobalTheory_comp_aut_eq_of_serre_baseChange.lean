-- Prove2me | Theorems.hex_a2.hex_ad.Thm_GlobalTheory_comp_aut_eq_of_serre_baseChange
-- name    : GlobalTheory.comp_aut_eq_of_serre_baseChange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:33:55.197891+00:00
-- url     : https://prove2.me/theorems/a2ada15a-de97-5167-ae04-bd9a4d6c4367
-- title:
--   Global Theory: comp aut eq of serre base Change
-- statement:
--   The Global Theory construction uses the comp aut eq of serre base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/CompAutEqOfSerreBaseChange.lean#L14-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/CompAutEqOfSerreBaseChange.lean#L14-L64

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_7a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SurjectiveAppOfIsAbelianScheme
import Definitions.hex_4d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CompAutEqOfSerreBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory

theorem GlobalTheory.comp_aut_eq_of_serre_baseChange (hB : PolBaseChangeSt) {S S' : Scheme.{0}} (f : S' ⟶ S)
    (P : PolAV S) (M : ℕ)
    (hS' : ∀ (P : PolAV S') (σ : P.A ≅ P.A), IsMonHom σ.hom →
      (∃ c : LB.Gen (LB.LinComb P.L (K := Fin 2) ![σ.hom.left, 𝟙 P.A.left] ![1, -1]), c.IsGen) →
      (∀ (T : Over S') (x : T ⟶ P.A), x ^ M = 1 → x ≫ σ.hom = x) → σ.hom = 𝟙 P.A)
    (σ : P.A ≅ P.A) (hσ : IsMonHom σ.hom) (V : S.Opens) (hV : ∀ y, f y ∈ V)
    (c : LB.Gen ((LB.LinComb P.L (K := Fin 2) ![σ.hom.left, 𝟙 P.A.left] ![1, -1]).pull
      (P.A.hom ⁻¹ᵁ V).ι)) (hc : c.IsGen)
    (hfix : ∀ (T : Over S) (x : T ⟶ P.A), x ^ M = 1 → x ≫ σ.hom = x) :
    ∃ (X : Scheme.{0}) (g : X ⟶ P.A.left) (q : X ⟶ S'), IsPullback g q P.A.hom f ∧
      g ≫ σ.hom.left = g := by sorry
