-- Prove2me | Theorems.hex_9a.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_relDim_mIdealOver_eq_trdeg_c22ca5eab55e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_relDim_mIdealOver_eq_trdeg_c22ca5eab55e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:18.220283+00:00
-- url     : https://prove2.me/theorems/9a829512-de28-5590-a7a0-052781f8b4dc
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization rel Dim m Ideal Over eq trdeg c22ca5eab55e: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization rel Dim m Idea
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization rel Dim m Ideal Over eq trdeg c22ca5eab55e construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization rel Dim m Ideal Over eq trdeg c22ca5eab55e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RelDimMIdealOverEqTrdeg.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RelDimMIdealOverEqTrdeg.lean#L16-L37

import Mathlib
import Definitions.hex_ae.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideRest
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
import Definitions.hex_ae.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RelDimMIdealOverEqTrdeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_relDim_mIdealOver_eq_trdeg_c22ca5eab55e {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K]
    {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω)
    (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    ∃ t : ℕ, Algebra.trdeg F (chartRingOver F y c) = t ∧
      relDim (mIdealOver F y) = ((t : ℕ) : WithBot (WithTop ℤ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«relDim_mIdealOver_eq_trdeg» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_relDim_mIdealOver_eq_trdeg_c22ca5eab55e
