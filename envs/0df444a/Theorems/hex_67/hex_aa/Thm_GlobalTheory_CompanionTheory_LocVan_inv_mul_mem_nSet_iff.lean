-- Prove2me | Theorems.hex_67.hex_aa.Thm_GlobalTheory_CompanionTheory_LocVan_inv_mul_mem_nSet_iff
-- name    : GlobalTheory.CompanionTheory.LocVan.inv_mul_mem_nSet_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:04:07.699215+00:00
-- url     : https://prove2.me/theorems/67aa0a13-f2ca-570d-9b2a-ac22f8731cad
-- title:
--   Loc Van: inv mul mem n Set iff
-- statement:
--   The Loc Van construction uses the inv mul mem n Set iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightNilradicalIntegralOne.lean#L38-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightNilradicalIntegralOne.lean#L38-L48

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_12.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariantStatement
import Definitions.hex_58.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightNilradicalIntegralOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan

theorem GlobalTheory.CompanionTheory.LocVan.inv_mul_mem_nSet_iff {n : ℕ} {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} (hW : W₁ ≤ W₂)
    (C : Set (GL (Fin n) ℂ)) (h : nilrad W₁ W₂) (x : GL (Fin n) ℂ) :
    (uOf h)⁻¹ * x ∈ nSet W₁ W₂ C ↔ x ∈ nSet W₁ W₂ C := by sorry
