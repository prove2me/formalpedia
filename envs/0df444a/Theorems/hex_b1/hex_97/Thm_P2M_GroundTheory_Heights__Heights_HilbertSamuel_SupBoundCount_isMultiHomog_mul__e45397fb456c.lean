-- Prove2me | Theorems.hex_b1.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_mul__e45397fb456c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_mul__e45397fb456c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:24:55.330138+00:00
-- url     : https://prove2.me/theorems/b1977da8-e0aa-5e89-98ea-747e3d2a971c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count is Multi Homog mul  e45397fb456c: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count is Multi Homog mul  e45397fb456c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count is Multi Homog mul  e45397fb456c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count is Multi Homog mul  e45397fb456c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L243-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean#L243-L248

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_mul__e45397fb456c {f g : MRing ι} {a b : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g b) :
    IsMultiHomog (f * g) (a + b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«isMultiHomog_mul'» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_mul__e45397fb456c
