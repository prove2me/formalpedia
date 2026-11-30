-- Prove2me | Theorems.hex_8a.hex_8b.Thm_P2M_GlobalTheory_K5_ZetaNonvanishing__valuation_sub_one_pow_sub_le_a42659ddd37b
-- name    : P2M_GlobalTheory_K5_ZetaNonvanishing__valuation_sub_one_pow_sub_le_a42659ddd37b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:29:46.795633+00:00
-- url     : https://prove2.me/theorems/8a8bf1a9-ae04-56dd-8ba7-b64746caf1f1
-- title:
--   P2 M Global Theory K5 Zeta Nonvanishing  valuation sub one pow sub le a42659ddd37b: P2 M Global Theory K5 Zeta Nonvanishing  valuation sub one pow sub le a42659ddd37b
-- statement:
--   The P2 M Global Theory K5 Zeta Nonvanishing  valuation sub one pow sub le a42659ddd37b construction uses the P2 M Global Theory K5 Zeta Nonvanishing  valuation sub one pow sub le a42659ddd37b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationTowerZetaSubOne.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationTowerZetaSubOne.lean#L12-L25

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_30.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubOnePowEqPrimeStatement
import Definitions.hex_d9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationTowerZetaSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.ZetaNonvanishing₂
variable {Ω : Type} [Field Ω]

theorem P2M_GlobalTheory_K5_ZetaNonvanishing__valuation_sub_one_pow_sub_le_a42659ddd37b (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (v : Valuation Ω ℝ≥0) (x : Ω) (hx : v x ≤ 1) :
    v ((x - 1) ^ p - (x ^ p - 1)) ≤ v (p : Ω) := by sorry

alias «GlobalTheory».«K5».«ZetaNonvanishing₂».«valuation_sub_one_pow_sub_le» := P2M_GlobalTheory_K5_ZetaNonvanishing__valuation_sub_one_pow_sub_le_a42659ddd37b
