-- Prove2me | Theorems.hex_c1.hex_af.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_mixedDiff_const_c4b2aa26db96
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_mixedDiff_const_c4b2aa26db96
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:28:43.567563+00:00
-- url     : https://prove2.me/theorems/c1af1120-b0fb-47bf-ac19-a472d8d34401
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg mixed Diff const c4b2aa26db96: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg mixed Diff const c4b2aa26db96
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg mixed Diff const c4b2aa26db96 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg mixed Diff const c4b2aa26db96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGenDeg.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGenDeg.lean#L60-L67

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_mixedDiff_const_c4b2aa26db96 {K : Type*} (D : ℕ) (b : K → ℤ) (h : (K → ℤ) → ℤ) :
    GroundTheory.Heights₂.Heights.NumbersDVR.mixedDiff (fun _ : Fin D => b) h =
      (GroundTheory.Heights₂.Heights.NumbersDVR.diffStep b)^[D] h := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGenDeg».«mixedDiff_const» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_mixedDiff_const_c4b2aa26db96
