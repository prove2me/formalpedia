-- Prove2me | Theorems.hex_4a.hex_ae.Thm_GlobalTheory_CompanionTheory_LocVan_exists_isCompact_uOf_subset
-- name    : GlobalTheory.CompanionTheory.LocVan.exists_isCompact_uOf_subset
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:04:03.421965+00:00
-- url     : https://prove2.me/theorems/4aae5b36-1010-57a2-bcef-9c6adb2abe65
-- title:
--   Loc Van: exists is Compact u Of subset
-- statement:
--   The Loc Van construction uses the exists is Compact u Of subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightNilradicalIntegralOne.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightNilradicalIntegralOne.lean#L10-L23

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

theorem GlobalTheory.CompanionTheory.LocVan.exists_isCompact_uOf_subset {n : ℕ} (W₁ W₂ : Submodule ℂ (Fin n → ℂ))
    (g : GL (Fin n) ℂ) {K : Set (GL (Fin n) ℂ)} (hK : IsCompact K) :
    ∃ C : Set (nilrad W₁ W₂), IsCompact C ∧ {Y : nilrad W₁ W₂ | (uOf Y)⁻¹ * g ∈ K} ⊆ C := by sorry
