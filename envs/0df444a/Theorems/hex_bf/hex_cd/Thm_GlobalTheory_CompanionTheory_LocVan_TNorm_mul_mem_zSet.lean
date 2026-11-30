-- Prove2me | Theorems.hex_bf.hex_cd.Thm_GlobalTheory_CompanionTheory_LocVan_TNorm_mul_mem_zSet
-- name    : GlobalTheory.CompanionTheory.LocVan.TNorm.mul_mem_zSet
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:06:31.571374+00:00
-- url     : https://prove2.me/theorems/bfcd37c6-f392-5c7b-a4c2-83058d9ab37d
-- title:
--   TNorm: mul mem z Set
-- statement:
--   The TNorm construction uses the mul mem z Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactConjTwistedCentralizer.lean#L85-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactConjTwistedCentralizer.lean#L85-L93

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_12.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralFiberDecompositionInvariantStatement
import Definitions.hex_44.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjTwistedCentralizer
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.TNorm
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LocVan.TNorm.mul_mem_zSet {T : Subgroup (GL (Fin n) ℂ)} {W₁ W₂ : Submodule ℂ (Fin n → ℂ)}
    {U : Set (GL (Fin n) ℂ)} {h : GL (Fin n) ℂ} (hh : h ∈ T) (x : GL (Fin n) ℂ) :
    h * x ∈ zSet T W₁ W₂ U ↔ x ∈ zSet T W₁ W₂ U := by sorry
