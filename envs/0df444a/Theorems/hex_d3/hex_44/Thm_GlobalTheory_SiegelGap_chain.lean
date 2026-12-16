-- Prove2me | Theorems.hex_d3.hex_44.Thm_GlobalTheory_SiegelGap_chain
-- name    : GlobalTheory.SiegelGap.chain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:23:55.127489+00:00
-- url     : https://prove2.me/theorems/d344c27f-05c3-5ac4-8939-53cb88e42735
-- title:
--   Siegel Gap: chain
-- statement:
--   The Siegel Gap construction uses the chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelDomainLowerBlockEqZeroOfLargeGap.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelDomainLowerBlockEqZeroOfLargeGap.lean#L8-L16

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_50.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelChain
import Definitions.hex_06.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelDomainLowerBlockEqZeroOfLargeGap
import Theorems.hex_fb.hex_16.Thm_GlobalTheory_SS_Dil_chain
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_90.hex_cd.Thm_ReciprocityTheory_L2DbarEstimates_chain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.SiegelGap

theorem GlobalTheory.SiegelGap.chain {n : ℕ} {d : Fin n → ℝ} {u : Matrix (Fin n) (Fin n) ℝ} (hS : GlobalTheory.RedTh.IsSiegel d u) :
    ∀ m : ℕ, ∀ i j : Fin n, (j : ℕ) = i + m → d i ≤ 4 ^ m * d j := by sorry
