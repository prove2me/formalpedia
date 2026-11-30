-- Prove2me | Theorems.hex_75.hex_34.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_cechHc_point_subsingleton_4f67bedc1eb0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_cechHc_point_subsingleton_4f67bedc1eb0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:55:44.739108+00:00
-- url     : https://prove2.me/theorems/75347173-9dd2-5a00-998e-7423a3efba6e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel cech Hc point subsingleton 4f67bedc1eb0: P2 M Ground Theory Heights  Heights Hilbert Samuel cech Hc point subsingleton 4f67bedc1eb0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel cech Hc point subsingleton 4f67bedc1eb0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel cech Hc point subsingleton 4f67bedc1eb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsEulerHilbert.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsEulerHilbert.lean#L29-L39

import Mathlib
import Definitions.hex_61.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GeneratedModOfSubsingleton
import Definitions.hex_4e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMultigradedHilbertPolynomial
import Definitions.hex_84.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEventualPolynomial
import Definitions.hex_7d.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEulerHilbert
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_cechHc_point_subsingleton_4f67bedc1eb0 {M : Type} [AddCommGroup M] [Module (MRingOver ℚ pointIdx) M] [Module ℚ M]
    [IsScalarTower ℚ (MRingOver ℚ pointIdx) M] (𝓜 : (Unit → ℤ) → Submodule ℚ M) (b : Unit → ℤ) (i : ℕ)
    (hi : 1 ≤ i) : Subsingleton (KH.cechHc pointIdx 𝓜 b i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«cechHc_point_subsingleton» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_cechHc_point_subsingleton_4f67bedc1eb0
