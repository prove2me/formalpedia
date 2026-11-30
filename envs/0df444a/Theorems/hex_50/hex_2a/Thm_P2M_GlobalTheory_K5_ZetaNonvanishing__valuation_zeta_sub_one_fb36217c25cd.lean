-- Prove2me | Theorems.hex_50.hex_2a.Thm_P2M_GlobalTheory_K5_ZetaNonvanishing__valuation_zeta_sub_one_fb36217c25cd
-- name    : P2M_GlobalTheory_K5_ZetaNonvanishing__valuation_zeta_sub_one_fb36217c25cd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:29:48.112526+00:00
-- url     : https://prove2.me/theorems/502afd95-8a1e-4130-bfcb-af7d644f91f7
-- title:
--   P2 M Global Theory K5 Zeta Nonvanishing  valuation zeta sub one fb36217c25cd: P2 M Global Theory K5 Zeta Nonvanishing  valuation zeta sub one fb36217c25cd
-- statement:
--   The P2 M Global Theory K5 Zeta Nonvanishing  valuation zeta sub one fb36217c25cd construction uses the P2 M Global Theory K5 Zeta Nonvanishing  valuation zeta sub one fb36217c25cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationTowerZetaSubOne.lean#L27-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationTowerZetaSubOne.lean#L27-L82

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

theorem P2M_GlobalTheory_K5_ZetaNonvanishing__valuation_zeta_sub_one_fb36217c25cd : ∀ (p : ℕ) [hpf : Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], p ≠ 2 → ∀ (T : Tower p Ω) (v : Valuation Ω ℝ≥0), v (p : Ω) < 1 → ∀ n : ℕ, 1 ≤ n → v (T.ζ n - 1) < 1 ∧ v (p : Ω) ≤ v (T.ζ 1 - 1) * v (T.ζ n - 1) := by sorry

alias «GlobalTheory».«K5».«ZetaNonvanishing₂».«valuation_zeta_sub_one» := P2M_GlobalTheory_K5_ZetaNonvanishing__valuation_zeta_sub_one_fb36217c25cd
