-- Prove2me | Theorems.hex_ae.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_vanish_new_ab0c0847d5e8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_vanish_new_ab0c0847d5e8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:10:08.694623+00:00
-- url     : https://prove2.me/theorems/aec2c519-fa00-5323-a345-b13b22cfbf9e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj vanish new ab0c0847d5e8: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj vanish new ab0c0847d5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj vanish new ab0c0847d5e8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Old Part Surj vanish new ab0c0847d5e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockOldPartSurj.lean#L301-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockOldPartSurj.lean#L301-L404

import Mathlib
import Definitions.hex_0e.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockOldPartSurj
import Definitions.hex_51.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockOldPartSurj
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockOldPartSurj
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_vanish_new_ab0c0847d5e8 {N : ℕ} (y : (Σ k, ι k) → Ω) (v : Fin N → Ω) (E : K → ℕ) (ρ : Ω) (G : Fin N → MRing ι)
    (hG : ∀ j, IsMultiHomog (G j) E) (hGy : ∀ j, aeval y (G j) = v j * ρ)
    {x : (Σ k, ι k) → ℂ} (hx : x ∈ mcPts (mCoordIdeal y)) {f : MRing (addIdx ι N)}
    (hf : f ∈ mCoordIdeal (addBlock y v)) :
    eval (addBlock x fun j => eval x (map (Int.castRingHom ℂ) (G j))) (map (Int.castRingHom ℂ) f) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockOldPartSurj».«vanish_new» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockOldPartSurj_vanish_new_ab0c0847d5e8
