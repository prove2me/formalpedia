-- Prove2me | Theorems.hex_55.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenFibNef_quotEquiv_mem_gradedPiece_822f085802fb
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenFibNef_quotEquiv_mem_gradedPiece_822f085802fb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:19.154004+00:00
-- url     : https://prove2.me/theorems/55d714b2-19c8-54f1-ba14-abcf99c27278
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Gen Fib Nef quot Equiv mem graded Piece 822f085802fb: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Gen
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Gen Fib Nef quot Equiv mem graded Piece 822f085802fb construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Gen Fib Nef quot Equiv mem graded Piece 822f085802fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PGenFibNef.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PGenFibNef.lean#L52-L57

import Mathlib
import Definitions.hex_95.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreExtra
import Definitions.hex_e1.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGenFibNef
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
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenFibNef_quotEquiv_mem_gradedPiece_822f085802fb (P : Ideal (MRing ι F₁)) (n : K → ℕ) (x : MRing ι F₁ ⧸ P)
    (hx : x ∈ gradedPiece P n) : quotEquiv e P x ∈ gradedPiece (P.map (map (e : F₁ →+* F₂))) n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«GenFibNef».«quotEquiv_mem_gradedPiece» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenFibNef_quotEquiv_mem_gradedPiece_822f085802fb
