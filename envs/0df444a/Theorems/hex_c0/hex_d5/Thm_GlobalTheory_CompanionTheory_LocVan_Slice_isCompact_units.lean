-- Prove2me | Theorems.hex_c0.hex_d5.Thm_GlobalTheory_CompanionTheory_LocVan_Slice_isCompact_units
-- name    : GlobalTheory.CompanionTheory.LocVan.Slice.isCompact_units
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:03:11.924152+00:00
-- url     : https://prove2.me/theorems/c0d5a250-cb7a-50dd-a452-992994666cc0
-- title:
--   Slice: is Compact units
-- statement:
--   The Slice construction uses the is Compact units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjCompactOfDiagonalNilradical.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjCompactOfDiagonalNilradical.lean#L32-L45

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

theorem GlobalTheory.CompanionTheory.LocVan.Slice.isCompact_units {n : ℕ} {B₁ B₂ : Set (Matrix (Fin n) (Fin n) ℂ)}
    (h₁ : IsCompact B₁) (h₂ : IsCompact B₂) :
    IsCompact {u : GL (Fin n) ℂ | u.val ∈ B₁ ∧ (u⁻¹ : GL (Fin n) ℂ).val ∈ B₂} := by sorry
