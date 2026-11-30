-- Prove2me | Theorems.hex_95.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_finrank_homog_e3f5aa7b7113
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_finrank_homog_e3f5aa7b7113
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:30:10.92314+00:00
-- url     : https://prove2.me/theorems/953a32aa-8b71-5547-93d0-bbc2a856694b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg finrank homog e3f5aa7b7113: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg finrank homog e3f5aa7b7113
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg finrank homog e3f5aa7b7113 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg finrank homog e3f5aa7b7113 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGenDeg.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGenDeg.lean#L15-L25

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_ae.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
import Definitions.hex_ba.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGenDeg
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter fwdDiff
open scoped Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseGenDeg

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_finrank_homog_e3f5aa7b7113 (D n : ℕ) :
    Module.finrank ℤ (homogeneousSubmodule (Fin (D + 1)) ℤ n) = (n + D).choose D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGenDeg».«finrank_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_finrank_homog_e3f5aa7b7113
