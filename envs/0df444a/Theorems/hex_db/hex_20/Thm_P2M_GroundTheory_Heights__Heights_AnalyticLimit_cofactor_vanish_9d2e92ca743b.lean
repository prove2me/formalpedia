-- Prove2me | Theorems.hex_db.hex_20.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_cofactor_vanish_9d2e92ca743b
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_cofactor_vanish_9d2e92ca743b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:16:31.879134+00:00
-- url     : https://prove2.me/theorems/db207f1c-ce9d-43d7-9556-3e2b4554b13d
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit cofactor vanish 9d2e92ca743b: P2 M Ground Theory Heights  Heights Analytic Limit cofactor vanish 9d2e92ca743b
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit cofactor vanish 9d2e92ca743b construction uses the P2 M Ground Theory Heights  Heights Analytic Limit cofactor vanish 9d2e92ca743b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PCoordDivDivisible.lean#L10-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PCoordDivDivisible.lean#L10-L42

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_a4.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PCoordDivDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm.A (coordDiv)
open Filter Topology

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_cofactor_vanish_9d2e92ca743b {D : ℕ} {Ω : Set (Fin D → ℂ)} (hΩ : IsOpen Ω) {F G : (Fin D → ℂ) → ℂ}
    {i k : Fin D} (hik : k ≠ i) (hG : AnalyticOnNhd ℂ G Ω) (hFG : ∀ z ∈ Ω, F z = z i * G z)
    (hF : ∀ z ∈ Ω, z k = 0 → F z = 0) {z : Fin D → ℂ} (hz : z ∈ Ω) (hzk : z k = 0) : G z = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«cofactor_vanish» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_cofactor_vanish_9d2e92ca743b
