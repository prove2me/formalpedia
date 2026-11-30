-- Prove2me | Theorems.hex_68.hex_42.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_eval_blockSubst_76f21aae2a23
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_eval_blockSubst_76f21aae2a23
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:13:01.799668+00:00
-- url     : https://prove2.me/theorems/684246fc-4ad9-5655-9bf0-318f26efffb7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Datum eval block Subst 76f21aae2a23: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Datum eval block Subst 76f21aae2a23
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Datum eval block Subst 76f21aae2a23 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Datum eval block Subst 76f21aae2a23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageDatum.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageDatum.lean#L27-L37

import Mathlib
import Definitions.hex_2d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageArith
import Definitions.hex_33.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResNullForm
import Definitions.hex_1f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageInverse
import Definitions.hex_64.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageMetrics
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_be.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageDatum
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageDatum
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_eval_blockSubst_76f21aae2a23 {J : Type} (k₀ : K) (M : Matrix J (ι k₀) ℤ) (f : MvPolynomial J ℤ)
    (z : (Σ k, ι k) → ℂ) :
    eval z (map (Int.castRingHom ℂ) (blockSubst k₀ M f)) =
      eval (blockMapC k₀ M z) (map (Int.castRingHom ℂ) f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageDatum».«eval_blockSubst» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_eval_blockSubst_76f21aae2a23
