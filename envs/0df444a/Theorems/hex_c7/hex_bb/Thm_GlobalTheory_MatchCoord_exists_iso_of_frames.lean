-- Prove2me | Theorems.hex_c7.hex_bb.Thm_GlobalTheory_MatchCoord_exists_iso_of_frames
-- name    : GlobalTheory.MatchCoord.exists_iso_of_frames
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:59:16.051416+00:00
-- url     : https://prove2.me/theorems/c7bb9e7a-439e-56e4-99a2-9e9d5024b31d
-- title:
--   Match Coord: exists iso of frames
-- statement:
--   The Match Coord construction uses the exists iso of frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MeetsOpensOfSeparatesSections.lean#L453-L482
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MeetsOpensOfSeparatesSections.lean#L453-L482

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
variable (P P' : PolAV (Spec (CommRingCat.of F)))
variable {P P'} {x : J → (baseOver (Spec (CommRingCat.of F)) ⟶ P.A)}
  {x' : J → (baseOver (Spec (CommRingCat.of F)) ⟶ P'.A)} {τ : J → P.L.ι → F} {τ' : J → P'.L.ι → F}

theorem GlobalTheory.MatchCoord.exists_iso_of_frames (hA : AmpleSt) {j₀ : J} (h₀ : x j₀ = 1) (h₀' : x' j₀ = 1)
    (hτ : ∀ j, IsFrameAt (F := F) P.L (x j).left (τ j)) (hτ' : ∀ j, IsFrameAt (F := F) P'.L (x' j).left (τ' j))
    {N M : ℕ} (hN : 4 ≤ N) (hM : M = N + 1) {I K : Type} [Fintype I] [Fintype K]
    (s : I → H0 P.L N) (s' : I → H0 P'.L N) (t : K → H0 P.L M) (t' : K → H0 P'.L M)
    (hs : ∀ u, InSpan P.A.hom s u) (hs' : ∀ u, InSpan P'.A.hom s' u)
    (ht : ∀ u, InSpan P.A.hom t u) (ht' : ∀ u, InSpan P'.A.hom t' u)
    (vs : ∀ i j, ∃ c, HasValueAt (F := F) (s i) (x j).left (τ j) c ∧ HasValueAt (F := F) (s' i) (x' j).left (τ' j) c)
    (vt : ∀ i j, ∃ c, HasValueAt (F := F) (t i) (x j).left (τ j) c ∧ HasValueAt (F := F) (t' i) (x' j).left (τ' j) c)
    (dense : SeparatesSections (F := F) P.L fun j => (x j).left)
    (dense' : SeparatesSections (F := F) P'.L fun j => (x' j).left) :
    ∃ β : P.A ≅ P'.A, IsMonHom β.hom ∧ (∀ j, x j ≫ β.hom = x' j) ∧
      ∃ w : LB.Iso P.L (P'.L.pull β.hom.left), w.IsGen ∧ ∀ j a a', ⊤ ≤ (x j).left ⁻¹ᵁ P.L.U a →
        ⊤ ≤ (x' j).left ⁻¹ᵁ P'.L.U a' → valF (F := F) (x j).left _ (w.s (fun _ => a', a)).val * τ j a = τ' j a' := by sorry
