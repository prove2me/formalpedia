-- Prove2me | Theorems.hex_74.hex_e8.Thm_GlobalTheory_CompanionTheory_DualCusp_isCuspForm_conj_invA
-- name    : GlobalTheory.CompanionTheory.DualCusp.isCuspForm_conj_invA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:10:02.756823+00:00
-- url     : https://prove2.me/theorems/74e8c39b-acd5-5fef-bbac-438d2da0c7ba
-- title:
--   Dual Cusp: is Cusp Form conj inv A
-- statement:
--   The Dual Cusp construction uses the is Cusp Form conj inv A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspFormConjugateInverse.lean#L256-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspFormConjugateInverse.lean#L256-L259

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_3a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothConjugateInverseMem
import Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartStarInvT
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_9c.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormConjugateInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open PositivityTheory.PRW.GKD GlobalTheory.SmGL GlobalTheory.ThetaPull
open GlobalTheory.CompanionTheory.DualCusp

theorem GlobalTheory.CompanionTheory.DualCusp.isCuspForm_conj_invA {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
    (φ : Sm E a) (hψ : (fun g => star (φ.1 (invA E a g))) ∈ Sm E a) (h : IsCuspForm φ) :
    IsCuspForm (⟨fun g => star (φ.1 (invA E a g)), hψ⟩ : Sm E a) := by sorry
