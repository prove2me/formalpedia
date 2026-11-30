-- Prove2me | Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
-- name    : GlobalTheory.SectionRingIso.core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:13:20.392558+00:00
-- url     : https://prove2.me/theorems/671c81c3-200b-420d-b30e-7a776fd97fdd
-- title:
--   Section Ring Iso: core
-- statement:
--   The Section Ring Iso construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRing.lean#L213-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRing.lean#L213-L359

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SectionRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {X X' Y Z : Scheme.{0}}

theorem GlobalTheory.SectionRingIso.core {L : LB X} {L' : LB X'} (θ : ∀ n : ℕ, 1 ≤ n → H0 L' n → H0 L n)
    (hmul : ∀ (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (a : H0 L' n) (b : H0 L' m) (d : H0 L' (n + m)),
      (∀ j : Fin 1 → L'.ι, (show Γ(X', ch L' j) from d.f j) =
        (show Γ(X', ch L' j) from a.f j) * (show Γ(X', ch L' j) from b.f j)) →
      ∀ j : Fin 1 → L.ι, (show Γ(X, ch L j) from (θ (n + m) (hn.trans (Nat.le_add_right n m)) d).f j) =
        (show Γ(X, ch L j) from (θ n hn a).f j) * (show Γ(X, ch L j) from (θ m hm b).f j))
    (Φ : X' ⟶ X) (hD : ∀ (n : ℕ) (hn : 1 ≤ n) (b : H0 L' n), Φ ⁻¹ᵁ nonzeroLocus (θ n hn b) = nonzeroLocus b)
    (hc : ∀ (n : ℕ) (hn : 1 ≤ n) (a b : H0 L' n) (x : X') (j : Fin 1 → L.ι) (k : Fin 1 → L'.ι),
      x ∈ nonzeroLocus b → Φ x ∈ L.U (j 0) → x ∈ L'.U (k 0) →
      vl (θ n hn a) Φ x j * vl b (𝟙 X') x k = vl (θ n hn b) Φ x j * vl a (𝟙 X') x k)
    (hcov : ∀ x : X', ∃ (n : ℕ) (_ : 1 ≤ n) (a : H0 L' n) (b : H0 L' (n + 1)),
      x ∈ nonzeroLocus a ∧ x ∈ nonzeroLocus b) :
    ∃ w : LB.Iso L' (L.pull Φ), w.IsGen ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z) (j : L.ι) (k : L'.ι),
      Φ (r z) ∈ L.U j → r z ∈ L'.U k → ∀ (n : ℕ) (hn : 1 ≤ n) (a : H0 L' n),
      vl (θ n hn a) (r ≫ Φ) z (fun _ => j) = (gw w r z j k).val ^ n * vl a r z (fun _ => k) := by sorry
