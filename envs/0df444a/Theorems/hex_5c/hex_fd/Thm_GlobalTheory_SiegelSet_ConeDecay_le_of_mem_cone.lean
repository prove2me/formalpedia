-- Prove2me | Theorems.hex_5c.hex_fd.Thm_GlobalTheory_SiegelSet_ConeDecay_le_of_mem_cone
-- name    : GlobalTheory.SiegelSet.ConeDecay.le_of_mem_cone
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:25:20.007656+00:00
-- url     : https://prove2.me/theorems/5cfd7b27-a5de-51dd-a7ec-d080eaa2915e
-- title:
--   Cone Decay: le of mem cone
-- statement:
--   The Cone Decay construction uses the le of mem cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelConeIntegralFinite.lean#L29-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelConeIntegralFinite.lean#L29-L48

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_9f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelConeIntegralFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.SiegelSet GlobalTheory.SiegelSet.ConeDecay

theorem GlobalTheory.SiegelSet.ConeDecay.le_of_mem_cone {r : ℕ} {c : ℝ} (hc : 0 < c) {t : Fin r → ℝ} (ht : t ∈ GlobalTheory.SiegelSet.cone r c) (i : Fin r) :
    min c 1 ^ r ≤ t i := by sorry
