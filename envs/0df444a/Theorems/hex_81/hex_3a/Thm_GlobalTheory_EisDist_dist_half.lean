-- Prove2me | Theorems.hex_81.hex_3a.Thm_GlobalTheory_EisDist_dist_half
-- name    : GlobalTheory.EisDist.dist_half
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:24.767992+00:00
-- url     : https://prove2.me/theorems/813ae75b-bfad-51c9-8465-b3ac9a5d576e
-- title:
--   Eis Dist: dist half
-- statement:
--   The Eis Dist construction uses the dist half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L306-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L306-L322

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

theorem GlobalTheory.EisDist.dist_half (p M : ℕ) (hp : 0 < p) (hM : 0 < M) (a : ℤ) :
    ∑ i ∈ range p, ((1 / 2 : ℚ) - frc (p * M) (a + M * i)) = 1 / 2 - frc M a := by sorry
