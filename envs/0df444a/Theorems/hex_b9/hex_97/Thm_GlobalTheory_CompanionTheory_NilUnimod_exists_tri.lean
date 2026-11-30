-- Prove2me | Theorems.hex_b9.hex_97.Thm_GlobalTheory_CompanionTheory_NilUnimod_exists_tri
-- name    : GlobalTheory.CompanionTheory.NilUnimod.exists_tri
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:06:07.513951+00:00
-- url     : https://prove2.me/theorems/b9979ea2-9ec7-562e-9a98-e9beba9f8553
-- title:
--   Nil Unimod: exists tri
-- statement:
--   The Nil Unimod construction uses the exists tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L128-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L128-L171

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_b9.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemNilSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilUnimod
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC (nilSet)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.NilUnimod.exists_tri {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} (h12 : W₁ ≤ W₂) :
    ∃ P Q R : Mat n, Tri P Q R ∧ (∀ v, v ∈ W₁ ↔ Q *ᵥ v = 0 ∧ R *ᵥ v = 0) ∧
      ∀ v, v ∈ W₂ ↔ R *ᵥ v = 0 := by sorry
