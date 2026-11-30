-- Prove2me | Theorems.hex_9c.hex_ab.Thm_GlobalTheory_EisDist_dist_frc_perm
-- name    : GlobalTheory.EisDist.dist_frc_perm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:53:09.927597+00:00
-- url     : https://prove2.me/theorems/9cab7d48-1785-425f-9076-7b35aee362b3
-- title:
--   Eis Dist: dist frc perm
-- statement:
--   The Eis Dist construction uses the dist frc perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L82-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisFDistribution.lean#L82-L93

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

theorem GlobalTheory.EisDist.dist_frc_perm {α : Type} [AddCommMonoid α] (p M : ℕ) (hp : 0 < p) (hM : 0 < M) (a : ℤ) (g : ℚ → α) :
    ∑ i ∈ range p, g (frc (p * M) (a + M * i)) = ∑ k ∈ range p, g ((frc M a + k) / p) := by sorry
