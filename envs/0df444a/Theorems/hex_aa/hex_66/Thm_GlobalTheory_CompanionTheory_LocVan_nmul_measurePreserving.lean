-- Prove2me | Theorems.hex_aa.hex_66.Thm_GlobalTheory_CompanionTheory_LocVan_nmul_measurePreserving
-- name    : GlobalTheory.CompanionTheory.LocVan.nmul_measurePreserving
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:04:07.964807+00:00
-- url     : https://prove2.me/theorems/aa66118f-cfdd-5d31-82fb-9e3a84658496
-- title:
--   Loc Van: nmul measure Preserving
-- statement:
--   The Loc Van construction uses the nmul measure Preserving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NilradicalTranslationMeasurePreserving.lean#L33-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NilradicalTranslationMeasurePreserving.lean#L33-L60

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_8e.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilradicalTranslationMeasurePreserving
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

theorem GlobalTheory.CompanionTheory.LocVan.nmul_measurePreserving : ∀ (n : ℕ) (W₁ W₂ : Submodule ℂ (Fin n → ℂ)) (hW : W₁ ≤ W₂) [MeasurableSpace (nilrad W₁ W₂)]
  [BorelSpace (nilrad W₁ W₂)] (ν : Measure (nilrad W₁ W₂)) [ν.IsAddHaarMeasure] (Y : nilrad W₁ W₂),
  MeasurePreserving (nmul hW Y) ν ν := by sorry
