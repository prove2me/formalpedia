-- Prove2me | Theorems.hex_5c.hex_58.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_homogenise
-- name    : PositivityTheory.UnitarySelfGeneration.AlgOv.homogenise
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:52:25.836571+00:00
-- url     : https://prove2.me/theorems/5c58c5c9-cda2-4902-b239-ad591323aa9d
-- title:
--   Alg Ov: homogenise
-- statement:
--   The Alg Ov construction uses the homogenise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/OAlgoverAlg.lean#L227-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/OAlgoverAlg.lean#L227-L243

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open scoped TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.AlgOv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {I : Type} [Fintype I] (k₀ : K) (ix : I ≃ ι k₀)

theorem PositivityTheory.UnitarySelfGeneration.AlgOv.homogenise (i₀ : I) (r : MRing (fun _ : Unit => I)) : ∃ (n : ℕ) (s : MRing (fun _ : Unit => I)),
    s.IsHomogeneous n ∧ ∀ (F : Type) [Field F] (x : (Σ _ : Unit, I) → F), x ⟨(), i₀⟩ ≠ 0 →
      aeval x s = x ⟨(), i₀⟩ ^ n * aeval (fun p => x p / x ⟨(), i₀⟩) r := by sorry
