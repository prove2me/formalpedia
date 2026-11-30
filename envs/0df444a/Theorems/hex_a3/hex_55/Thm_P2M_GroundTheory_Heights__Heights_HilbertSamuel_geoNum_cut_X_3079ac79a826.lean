-- Prove2me | Theorems.hex_a3.hex_55.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_geoNum_cut_X_3079ac79a826
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_geoNum_cut_X_3079ac79a826
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:27:28.463182+00:00
-- url     : https://prove2.me/theorems/a3551b67-ba62-5eb6-b854-e05e815efdf0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel geo Num cut X 3079ac79a826: P2 M Ground Theory Heights  Heights Hilbert Samuel geo Num cut X 3079ac79a826
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel geo Num cut X 3079ac79a826 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel geo Num cut X 3079ac79a826 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbert.lean#L34-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbert.lean#L34-L53

import Mathlib
import Definitions.hex_a4.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsModulePieceHilbert
import Definitions.hex_0b.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_a6.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_geoNum_cut_X_3079ac79a826 [DecidableEq K] : ∀ (n : ℕ) (V : Ideal (MRing ι)) (a : Fin (n + 1) → K → ℤ) (k : K)
    (i : ι k), IsMultiProjPrime V → charOf V ≠ 0 →
    ringKrullDim (MRing ι ⧸ V) = ((n + 1 + Fintype.card K : ℕ) : WithBot ℕ∞) →
    (X ⟨k, i⟩ : MRing ι) ∉ V →
    (a (Fin.last n) = fun k' => if k' = k then 1 else 0) →
    geoNum (n + 1) V a = ∑ᶠ W' ∈ divSupp V (X ⟨k, i⟩),
      (multAt (V ⊔ Ideal.span {(X ⟨k, i⟩ : MRing ι)}) W' : ℤ) * geoNum n W' (Fin.init a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«geoNum_cut_X» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_geoNum_cut_X_3079ac79a826
