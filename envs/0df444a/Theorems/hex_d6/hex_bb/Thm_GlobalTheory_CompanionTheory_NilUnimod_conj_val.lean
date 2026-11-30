-- Prove2me | Theorems.hex_d6.hex_bb.Thm_GlobalTheory_CompanionTheory_NilUnimod_conj_val
-- name    : GlobalTheory.CompanionTheory.NilUnimod.conj_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:05:43.360928+00:00
-- url     : https://prove2.me/theorems/d6bb42c5-5ae8-596f-b01b-940de5752686
-- title:
--   Nil Unimod: conj val
-- statement:
--   The Nil Unimod construction uses the conj val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L227-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L227-L268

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

theorem GlobalTheory.CompanionTheory.NilUnimod.conj_val {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} {P Q R : Mat n} (h : Tri P Q R)
    (h1 : ∀ v, v ∈ W₁ ↔ Q *ᵥ v = 0 ∧ R *ᵥ v = 0) (h2 : ∀ v, v ∈ W₂ ↔ R *ᵥ v = 0)
    {u : G n} (hu : u ∈ nilSet W₁ W₂) (t : ℂˣ) :
    (gA h t * u * (gA h t)⁻¹).val =
      1 + (t : ℂ) • (P * (u.val - 1) * Q + Q * (u.val - 1) * R) +
        (t : ℂ) ^ 2 • (P * (u.val - 1) * R) := by sorry
