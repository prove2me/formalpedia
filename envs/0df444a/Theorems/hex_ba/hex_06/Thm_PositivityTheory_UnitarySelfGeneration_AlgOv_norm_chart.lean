-- Prove2me | Theorems.hex_ba.hex_06.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_norm_chart
-- name    : PositivityTheory.UnitarySelfGeneration.AlgOv.norm_chart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:40:58.100988+00:00
-- url     : https://prove2.me/theorems/ba069012-e121-581a-b5ae-fc5f61e85314
-- title:
--   Alg Ov: norm chart
-- statement:
--   The Alg Ov construction uses the norm chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/OAlgoverAlg.lean#L254-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/OAlgoverAlg.lean#L254-L337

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

theorem PositivityTheory.UnitarySelfGeneration.AlgOv.norm_chart {y : (Σ k, ι k) → Ω} {Ωf : Type} [Field Ωf] [Algebra Ωf Ω] [Algebra.IsAlgebraic Ωf Ω]
    (yf : I → Ωf) (hyf : ∀ i, y ⟨k₀, ix i⟩ = algebraMap Ωf Ω (yf i))
    (gen : Subfield.closure (Set.range fun ij : I × I => yf ij.1 / yf ij.2) = ⊤)
    {b : MRing ι} {d : K → ℕ} (hd : IsMultiHomog b d) (hb : b ∉ mCoordIdeal y) (c : ∀ k, ι k) :
    ∃ (n : ℕ) (s : MRing (fun _ : Unit => I)), s.IsHomogeneous n ∧
      ((∀ k, y ⟨k, c k⟩ ≠ 0) → aeval (y ∘ blk k₀ ix) s ≠ 0) ∧ (¬ (∀ k, y ⟨k, c k⟩ ≠ 0) → s = 1) ∧
      ∀ w ∈ mcPts (mCoordIdeal y), (∀ k, w ⟨k, c k⟩ ≠ 0) → aeval w b = 0 → aeval (w ∘ blk k₀ ix) s = 0 := by sorry
