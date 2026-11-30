-- Prove2me | Theorems.hex_9f.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsSeparated_rep_cross_5da20567210e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsSeparated_rep_cross_5da20567210e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:27:09.013221+00:00
-- url     : https://prove2.me/theorems/9f7bd48e-d620-44f5-8784-423aff3f4c7e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Separated rep cross 5da20567210e: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Separated rep cross 5da20567210e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Separated rep cross 5da20567210e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Separated rep cross 5da20567210e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsSeparated.lean#L51-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsSeparated.lean#L51-L74

import Mathlib
import Definitions.hex_2f.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionsSeparated
import Definitions.hex_61.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGridSeparation
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_59.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsSeparated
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionsSeparated
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsSeparated_rep_cross_5da20567210e {y : (Σ k, ι k) → Ω} {a : K → ℤ} {τ : ℕ} {s : Ω} {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal y)) {g h g' h' : MRing ι} (hr : IsRepAt y a τ s z g h)
    (hr' : IsRepAt y a τ s z g' h') :
    eval z (map (Int.castRingHom ℂ) g) * eval z (map (Int.castRingHom ℂ) h') =
      eval z (map (Int.castRingHom ℂ) g') * eval z (map (Int.castRingHom ℂ) h) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionsSeparated».«rep_cross» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsSeparated_rep_cross_5da20567210e
