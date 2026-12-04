-- Prove2me | Theorems.hex_bf.hex_24.Thm_GlobalTheory_SiegelSet_ConeDecay_zpow_le_of_le
-- name    : GlobalTheory.SiegelSet.ConeDecay.zpow_le_of_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:25:47.782713+00:00
-- url     : https://prove2.me/theorems/bf248f2a-72ae-5b1d-8c08-71ab125beea6
-- title:
--   Cone Decay: zpow le of le
-- statement:
--   The Cone Decay construction uses the zpow le of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelConeIntegralFinite.lean#L50-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelConeIntegralFinite.lean#L50-L67

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_9f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelConeIntegralFinite
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.SiegelSet.ConeDecay.zpow_le_of_le {m t : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (ht : m ≤ t) {K : ℕ} {e : ℤ} (h1 : -(K : ℤ) ≤ e)
    (h2 : e ≤ K) : t ^ e ≤ m⁻¹ ^ K * (1 + t) ^ K := by sorry
