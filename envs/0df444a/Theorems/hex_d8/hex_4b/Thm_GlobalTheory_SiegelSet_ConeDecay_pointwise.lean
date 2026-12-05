-- Prove2me | Theorems.hex_d8.hex_4b.Thm_GlobalTheory_SiegelSet_ConeDecay_pointwise
-- name    : GlobalTheory.SiegelSet.ConeDecay.pointwise
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:25:32.62209+00:00
-- url     : https://prove2.me/theorems/d84b76a2-62d9-56a6-88b4-b2ba43152dbf
-- title:
--   Cone Decay: pointwise
-- statement:
--   The Cone Decay construction uses the pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelConeIntegralFinite.lean#L82-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelConeIntegralFinite.lean#L82-L135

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

theorem GlobalTheory.SiegelSet.ConeDecay.pointwise (f n r K : ℕ) (hK : K = 2 * f * (n + 2 * r + 1) + 1) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    {t : Fin r → ℝ} (htm : ∀ i, m ≤ t i) :
    ((1 + ∏ i, t i) ^ ((K + 2) * r))⁻¹ *
        ((∏ i : Fin r, t i ^ (2 * (f : ℤ) * ((n : ℤ) - 2 * (i.val : ℤ) - 1))) * ∏ i, t i)⁻¹ ≤
      ∏ j, (m⁻¹ ^ K / (m ^ r) ^ (K + 2) * (1 + t j ^ 2)⁻¹) := by sorry
