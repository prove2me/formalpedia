-- Prove2me | Theorems.hex_a0.hex_14.Thm_GlobalTheory_CompanionTheory_LocVan_Slice_conj_uOf_val
-- name    : GlobalTheory.CompanionTheory.LocVan.Slice.conj_uOf_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:19:59.308544+00:00
-- url     : https://prove2.me/theorems/a014670e-3faf-5922-b658-49c13f8bb35b
-- title:
--   Slice: conj u Of val
-- statement:
--   The Slice construction uses the conj u Of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjCompactOfDiagonalNilradical.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjCompactOfDiagonalNilradical.lean#L47-L51

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_1e.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjCompactOfDiagonalNilradical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.Slice

theorem GlobalTheory.CompanionTheory.LocVan.Slice.conj_uOf_val {n : ℕ} {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} (P : GL (Fin n) ℂ)
    (X : nilrad W₁ W₂) :
    (P⁻¹ * uOf X * P).val = 1 + (P⁻¹ : GL (Fin n) ℂ).val * X.1 * P.val := by sorry
