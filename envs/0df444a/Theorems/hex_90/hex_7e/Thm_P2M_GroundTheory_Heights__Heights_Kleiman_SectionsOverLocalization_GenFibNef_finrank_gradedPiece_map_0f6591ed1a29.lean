-- Prove2me | Theorems.hex_90.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenFibNef_finrank_gradedPiece_map_0f6591ed1a29
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenFibNef_finrank_gradedPiece_map_0f6591ed1a29
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:43.461136+00:00
-- url     : https://prove2.me/theorems/907eccfc-fc06-5f11-8ee6-767e27e00ae2
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Gen Fib Nef finrank graded Piece map 0f6591ed1a29: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Gen Fib
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Gen Fib Nef finrank graded Piece map 0f6591ed1a29 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Gen Fib Nef finrank graded Piece map 0f6591ed1a29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PGenFibNef.lean#L59-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PGenFibNef.lean#L59-L90

import Mathlib
import Definitions.hex_95.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreExtra
import Definitions.hex_e1.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGenFibNef
import Theorems.hex_91.hex_65.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_finrank_gradedPiece_map_d80caa80bd95

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight IsMultiHomog IsMultiProjPrime gradedPiece hilbFn intNum
  genFib)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.GenFibNef
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {F₁ F₂ : Type} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenFibNef_finrank_gradedPiece_map_0f6591ed1a29 (P : Ideal (MRing ι F₁)) (n : K → ℕ) :
    Module.finrank F₂ (gradedPiece (P.map (map (e : F₁ →+* F₂))) n) =
      Module.finrank F₁ (gradedPiece P n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«GenFibNef».«finrank_gradedPiece_map» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenFibNef_finrank_gradedPiece_map_0f6591ed1a29
