-- Prove2me | Theorems.hex_92.hex_96.Thm_GlobalTheory_MatchCoord_MeetsOpens_exists_lbIso
-- name    : GlobalTheory.MatchCoord.MeetsOpens.exists_lbIso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:12:49.665151+00:00
-- url     : https://prove2.me/theorems/92966e99-5e0f-5f86-beca-d73acaee5fbf
-- title:
--   Meets Opens: exists lb Iso
-- statement:
--   The Meets Opens construction uses the exists lb Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MeetsOpensOfSeparatesSections.lean#L328-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MeetsOpensOfSeparatesSections.lean#L328-L406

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
variable {x : J → (Sp F ⟶ X)} {x' : J → (Sp F ⟶ X')}
variable {L : LB X} {L' : LB X'}

theorem GlobalTheory.MatchCoord.MeetsOpens.exists_lbIso [IsReduced X] (hx : MeetsOpens x) (β : X ⟶ X') (hβ : ∀ j, x j ≫ β = x' j)
    {τ : J → L.ι → F} {τ' : J → L'.ι → F} (hτ : ∀ j, IsFrameAt L (x j) (τ j)) (hτ' : ∀ j, IsFrameAt L' (x' j) (τ' j))
    {N M : ℕ} (hM : M = N + 1) {I₁ κ : Type} (s : I₁ → H0 L N) (s' : I₁ → H0 L' N) (t : κ → H0 L M) (t' : κ → H0 L' M)
    (hs : ⨆ i, nonzeroLocus (s i) = ⊤) (hs' : ⨆ i, nonzeroLocus (s' i) = ⊤)
    (ht : ⨆ i, nonzeroLocus (t i) = ⊤) (ht' : ⨆ i, nonzeroLocus (t' i) = ⊤)
    (vs : ∀ i j, ∃ c, HasValueAt (s i) (x j) (τ j) c ∧ HasValueAt (s' i) (x' j) (τ' j) c)
    (vt : ∀ i j, ∃ c, HasValueAt (t i) (x j) (τ j) c ∧ HasValueAt (t' i) (x' j) (τ' j) c) :
    ∃ w : LB.Iso L (L'.pull β), w.IsGen ∧ ∀ j a a', ⊤ ≤ x j ⁻¹ᵁ L.U a → ⊤ ≤ x' j ⁻¹ᵁ L'.U a' →
      valF (x j) _ (w.s (fun _ => a', a)).val * τ j a = τ' j a' := by sorry
