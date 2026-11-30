-- Prove2me | Theorems.hex_d5.hex_ae.Thm_GlobalTheory_OneBasis_TraitDescent_lin_iff_sum
-- name    : GlobalTheory.OneBasis.TraitDescent.lin_iff_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:26:52.631538+00:00
-- url     : https://prove2.me/theorems/d5ae53f8-fc32-4d5b-bbaf-0f4e54036084
-- title:
--   Trait Descent: lin iff sum
-- statement:
--   The Trait Descent construction uses the lin iff sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TraitSectionBasisDescendsFiniteDvrExtension.lean#L261-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TraitSectionBasisDescendsFiniteDvrExtension.lean#L261-L271

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_0b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMoveMap
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraitSectionBasisDescendsFiniteDvrExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.TraitDescent
open GlobalTheory.FieldBaseChange GlobalTheory.ThetaSpecialise TopologicalSpace
variable {Z : Scheme.{0}} (G : Over Z) (L : LB G.left) (N : ℕ) {R R' : Type} [CommRing R] [CommRing R']
variable {G L N} (hL : L.IsLB)
include hL

theorem GlobalTheory.OneBasis.TraitDescent.lin_iff_sum {T : Over Z} {χ' : Sp R' ⟶ Z} (h : Over.mk χ' ⟶ T) {n : ℕ} (b : Fin n → LB.Sec (LPow G L (N : ℤ) T))
    (t : Fin n → Sc G L N χ') (ht : ∀ i y J, Good L y J → sval (t i) (𝟙 _) y J =
      sval (L := L) (φ := fun _ : Fin 1 => (snd T G).left) (ε := fun _ => (N : ℤ)) (b i) (h ▷ G).left y J)
    (c : Fin n → R') (s : Sc G L N χ') : Lin G L N h b (fun i => fnR (c i)) s ↔ s = ∑ i, c i • t i := by sorry
