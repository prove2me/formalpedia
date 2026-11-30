-- Prove2me | Theorems.hex_64.hex_8f.Thm_GlobalTheory_CompanionTheory_NilUnimod_rightInvariant
-- name    : GlobalTheory.CompanionTheory.NilUnimod.rightInvariant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:04:17.173+00:00
-- url     : https://prove2.me/theorems/648f602c-334b-51aa-9d0d-4ed78b9b9be7
-- title:
--   Nil Unimod: right Invariant
-- statement:
--   The Nil Unimod construction uses the right Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemNilSet.lean#L89-L92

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
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]

theorem GlobalTheory.CompanionTheory.NilUnimod.rightInvariant
    (hc : ∀ (u : H), ∀ C ∈ 𝓝 (1 : H), ∃ φ : H ≃* H, Continuous φ ∧ Continuous φ.symm ∧ φ u ∈ C)
    (ν : Measure H) [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by sorry
