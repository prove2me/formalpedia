-- Prove2me | Theorems.hex_d2.hex_6b.Thm_GlobalTheory_SectionRingIso_alg_iff
-- name    : GlobalTheory.SectionRingIso.alg_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:09:39.375254+00:00
-- url     : https://prove2.me/theorems/d26b0439-c9e8-4433-9980-647677c035c2
-- title:
--   Section Ring Iso: alg iff
-- statement:
--   The Section Ring Iso construction uses the alg iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRing.lean#L93-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsIsoOfSectionRing.lean#L93-L147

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

theorem GlobalTheory.SectionRingIso.alg_iff {T : Type} [CommRing T] {S : ℕ → Type} (A B : ∀ n : ℕ, 1 ≤ n → S n → T)
    (hm : ∀ (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (a : S n) (b : S m), ∃ d : S (n + m),
      A (n + m) (hn.trans (Nat.le_add_right n m)) d = A n hn a * A m hm b ∧
      B (n + m) (hn.trans (Nat.le_add_right n m)) d = B n hn a * B m hm b)
    (hc : ∀ (n : ℕ) (hn : 1 ≤ n) (a b : S n), IsUnit (B n hn b) → A n hn a * B n hn b = A n hn b * B n hn a)
    {n : ℕ} (hn : 1 ≤ n) (a : S n) (b : S (n + 1)) (ua : IsUnit (A n hn a))
    (ub : IsUnit (B (n + 1) (Nat.le_add_left 1 n) b)) (u : T) :
    (∀ (k : ℕ) (hk : 1 ≤ k) (s : S k), A k hk s = u ^ k * B k hk s) ↔
      u * (A n hn a * B (n + 1) (Nat.le_add_left 1 n) b) = A (n + 1) (Nat.le_add_left 1 n) b * B n hn a := by sorry
