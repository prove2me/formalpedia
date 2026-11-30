-- Prove2me | Theorems.hex_d7.hex_59.Thm_GlobalTheory_inert_fixes_root_of_unit_ratio
-- name    : GlobalTheory.inert_fixes_root_of_unit_ratio
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:37:56.274413+00:00
-- url     : https://prove2.me/theorems/d759134b-ceef-479e-bb0d-ab61038cb348
-- title:
--   Global Theory: inert fixes root of unit ratio
-- statement:
--   The Global Theory construction uses the inert fixes root of unit ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertFixesRootOfUnitRatio.lean#L6-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertFixesRootOfUnitRatio.lean#L6-L58

import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_46.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertFixesRootOfUnitRatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory

theorem GlobalTheory.inert_fixes_root_of_unit_ratio (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (B : ValuationSubring Ω)
    (g : Ω ≃ₐ[K] Ω) (N : ℕ) (c θ : Ω) :
    0 < N → B.valuation (N : Ω) = 1 → Inert B g → g c = c → c ≠ 0 → g (θ ^ N) = θ ^ N →
      B.valuation (θ ^ N / c ^ N) = 1 → g θ = θ := by sorry
