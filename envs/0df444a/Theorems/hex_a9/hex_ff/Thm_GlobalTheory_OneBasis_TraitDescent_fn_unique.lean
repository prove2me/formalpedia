-- Prove2me | Theorems.hex_a9.hex_ff.Thm_GlobalTheory_OneBasis_TraitDescent_fn_unique
-- name    : GlobalTheory.OneBasis.TraitDescent.fn_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:28:14.900111+00:00
-- url     : https://prove2.me/theorems/a9ffc95a-49f3-4ee1-8b7c-0dc13f1b3888
-- title:
--   Trait Descent: fn unique
-- statement:
--   The Trait Descent construction uses the fn unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TraitSectionBasisDescendsFiniteDvrExtension.lean#L160-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TraitSectionBasisDescendsFiniteDvrExtension.lean#L160-L172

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
variable {S F : Type} [CommRing S] [CommRing F] {fS : S →+* F} {X Y Y' : Scheme.{0}}
  {π : Y ⟶ Spec (CommRingCat.of S)} {π' : Y' ⟶ Spec (CommRingCat.of F)} {p : Y' ⟶ Y}
  (H : IsPullback p π' π (Spec.map (CommRingCat.ofHom fS))) {n : ℕ} (c : Fin n → F)
variable [Flat π] (hi : ∀ a : Fin n → S, ∑ i, fS (a i) * c i = 0 → ∀ i, a i = 0)
include H hi

theorem GlobalTheory.OneBasis.TraitDescent.fn_unique {U : Y.Opens} (a b : Fin n → Γ(Y, U))
    (h : ∀ y, p y ∈ U → ∑ i, constVal π' y (c i) * gs p y U (a i) = ∑ i, constVal π' y (c i) * gs p y U (b i))
    (i : Fin n) : a i = b i := by sorry
