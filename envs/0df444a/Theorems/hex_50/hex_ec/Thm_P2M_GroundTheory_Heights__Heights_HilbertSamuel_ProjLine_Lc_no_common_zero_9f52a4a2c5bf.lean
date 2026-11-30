-- Prove2me | Theorems.hex_50.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_Lc_no_common_zero_9f52a4a2c5bf
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_Lc_no_common_zero_9f52a4a2c5bf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:23:38.371448+00:00
-- url     : https://prove2.me/theorems/50ecb6bc-f132-5d38-a30a-fa6a7706a8cd
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line Lc no common zero 9f52a4a2c5bf: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line Lc no common zero 9f52a4a2c5bf
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line Lc no common zero 9f52a4a2c5bf construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line Lc no common zero 9f52a4a2c5bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/FibreNormCharpolyFalse.lean#L200-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/FibreNormCharpolyFalse.lean#L200-L215

import Mathlib
import Definitions.hex_2b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormCharpoly
import Definitions.hex_b8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FibreNormCharpolyFalse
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
open ProjLine

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_Lc_no_common_zero_9f52a4a2c5bf : ∀ z ∈ mcPts (mCoordIdeal (ι := GlobalTheory (Fin 2)) y), ∃ j : Fin 2,
    eval z (map (Int.castRingHom ℂ) (Lc j)) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjLine».«Lc_no_common_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_Lc_no_common_zero_9f52a4a2c5bf
