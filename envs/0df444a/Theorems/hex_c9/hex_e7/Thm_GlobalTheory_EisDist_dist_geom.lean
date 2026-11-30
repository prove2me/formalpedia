-- Prove2me | Theorems.hex_c9.hex_e7.Thm_GlobalTheory_EisDist_dist_geom
-- name    : GlobalTheory.EisDist.dist_geom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:52:58.795395+00:00
-- url     : https://prove2.me/theorems/c9e7e97c-91df-4548-91da-fc83e55e7178
-- title:
--   Eis Dist: dist geom
-- statement:
--   The Eis Dist construction uses the dist geom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L154-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L154-L177

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisDist

theorem GlobalTheory.EisDist.dist_geom (p M : ℕ) {K : Type} [Field K] (ζ : K) (hζ : IsPrimitiveRoot ζ (p * M)) (hp : 0 < p)
    (hM : 0 < M) (a d : ℤ) :
    ∑ i ∈ range p, ζ ^ ((a + M * i) * d) = if (p : ℤ) ∣ d then (p : K) * ζ ^ (a * d) else 0 := by sorry
