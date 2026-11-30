-- Prove2me | Theorems.hex_c3.hex_bd.Thm_GlobalTheory_AlgebraiseGen_existsUnique_rel_of_lim
-- name    : GlobalTheory.AlgebraiseGen.existsUnique_rel_of_lim
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:42.391858+00:00
-- url     : https://prove2.me/theorems/c3bdf041-c33a-4261-930f-04961038b4d1
-- title:
--   Algebraise Gen: exists Unique rel of lim
-- statement:
--   The Algebraise Gen construction uses the exists Unique rel of lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsoPolarisedOfCompatibleThickeningsSquare.lean#L23-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsoPolarisedOfCompatibleThickeningsSquare.lean#L23-L66

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_d7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSectionCompatibleSquareThickeningStatement
import Definitions.hex_c6.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineCoverSquarePolarisationSectionsStatement
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsoPolarisedOfCompatibleThickeningsSquare
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AlgebraiseGen
open GlobalTheory.Algebraise GlobalTheory.SectionRingIso ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) [IsAdicComplete I R]

theorem GlobalTheory.AlgebraiseGen.existsUnique_rel_of_lim (P : PolAV (Spec (CommRingCat.of R))) {M : LB P.A.left} (hM : M.IsLB)
    (hlim : ∀ n : ℕ, 1 ≤ n → ∀ s : ∀ e : ℕ, LB.Sec (LB.LinComb M (K := Fin 1) (fun _ => (fstG I e P.A).left)
      (fun _ => (n : ℤ))), (∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e P.A).left) (z : Z)
        (J : (Z ⟶ P.A.left) → M.ι), Good M z J → sval (s (e + 1)) (r ≫ thickMap R I e P.A) z J = sval (s e) r z J) →
      ∃! σ : H0 M n, ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e P.A).left) (z : Z)
        (J : (Z ⟶ P.A.left) → M.ι), Good M z J → sval σ (r ≫ (fstG I e P.A).left) z J = sval (s e) r z J)
    {X : Scheme.{0}} {L : LB X}
    (hL : L.IsLB) (g : ∀ e, (thickObj R I e P.A).left ⟶ X)
    (v : ∀ e, LB.Iso (M.pull (fstG I e P.A).left) (L.pull (g e))) (hv : ∀ e, (v e).IsGen)
    (hg : ∀ e, thickMap R I e P.A ≫ g (e + 1) = g e)
    (hc : ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e P.A).left) (z : Z) (j : L.ι) (j' : M.ι),
      g e (r z) ∈ L.U j → (fstG I e P.A).left (r z) ∈ M.U j' →
      gw (v (e + 1)) (r ≫ thickMap R I e P.A) z j (fun _ => j') = gw (v e) r z j (fun _ => j'))
    {n : ℕ} (hn : 1 ≤ n) (b : H0 L n) :
    ∃! a : H0 M n, Rel (T := fun e => (thickObj R I e P.A).left) g (fun e => (fstG I e P.A).left) v a b := by sorry
