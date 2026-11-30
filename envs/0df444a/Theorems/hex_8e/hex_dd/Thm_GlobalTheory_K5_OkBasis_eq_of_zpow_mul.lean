-- Prove2me | Theorems.hex_8e.hex_dd.Thm_GlobalTheory_K5_OkBasis_eq_of_zpow_mul
-- name    : GlobalTheory.K5.OkBasis.eq_of_zpow_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:48:14.467041+00:00
-- url     : https://prove2.me/theorems/8eddd4c0-8db3-5a55-9b1f-10b38dc12632
-- title:
--   Ok Basis: eq of zpow mul
-- statement:
--   The Ok Basis construction uses the eq of zpow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralBasisOfIntegralAlgebraicElements.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralBasisOfIntegralAlgebraicElements.lean#L14-L26

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OkBasis
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)

theorem GlobalTheory.K5.OkBasis.eq_of_zpow_mul {c a b : ℝ≥0} (h0 : 0 < c) (h1 : c < 1) (ha : c < a) (ha1 : a ≤ 1) (hb : c < b) (hb1 : b ≤ 1)
    {k l : ℤ} (h : c ^ k * a = c ^ l * b) : a = b := by sorry
