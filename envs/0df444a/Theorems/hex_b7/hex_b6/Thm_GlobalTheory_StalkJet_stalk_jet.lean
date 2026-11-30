-- Prove2me | Theorems.hex_b7.hex_b6.Thm_GlobalTheory_StalkJet_stalk_jet
-- name    : GlobalTheory.StalkJet.stalk_jet
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:16:20.899486+00:00
-- url     : https://prove2.me/theorems/b7b606b5-2640-4380-bfd3-903635966912
-- title:
--   Stalk Jet: stalk jet
-- statement:
--   The Stalk Jet construction uses the stalk jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/IsLocalRingOfAug.lean#L122-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/IsLocalRingOfAug.lean#L122-L149

import Mathlib
import Definitions.hex_8c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TopLeAlgOverHom
import Definitions.hex_64.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsLocalRingOfAug
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF GlobalTheory.CubeFib
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AddCurve
open GlobalTheory GlobalTheory.StalkJet
variable {k : Type} [Field k]

theorem GlobalTheory.StalkJet.stalk_jet : ∀ (k : Type) [Field k] (B : Over (Sp k)) [GrpObj B] [IsCommMonObj B], Smooth B.hom → ∀ (g : ℕ) (F : FGLaw k g) (x : ∀ m : ℕ, algOver k (JetR k (Fin 1 × Fin g) m) ⟶ B), IsChartJ B F x → ∀ (b : B.left), b = η[B].left (closedPoint k) → ∀ [Algebra k (B.left.presheaf.stalk b)], B.left.fromSpecStalk b ≫ B.hom = spMap (algebraMap k (B.left.presheaf.stalk b)) → ∀ m : ℕ, ∃ τ : B.left.presheaf.stalk b →ₐ[k] JetR k (Fin 1 × Fin g) m, spMap (τ : B.left.presheaf.stalk b →+* JetR k (Fin 1 × Fin g) m) ≫ B.left.fromSpecStalk b = (x m).left ∧ Function.Surjective τ ∧ ∀ a, τ a = 0 ↔ a ∈ maximalIdeal (B.left.presheaf.stalk b) ^ (m + 1) := by sorry
