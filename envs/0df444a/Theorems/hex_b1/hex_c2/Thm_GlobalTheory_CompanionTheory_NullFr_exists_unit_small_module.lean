-- Prove2me | Theorems.hex_b1.hex_c2.Thm_GlobalTheory_CompanionTheory_NullFr_exists_unit_small_module
-- name    : GlobalTheory.CompanionTheory.NullFr.exists_unit_small_module
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:37:39.659923+00:00
-- url     : https://prove2.me/theorems/b1c2924d-f4ed-5325-9fb7-d6cb7acaa436
-- title:
--   Null Fr: exists unit small module
-- statement:
--   The Null Fr construction uses the exists unit small module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasureComplementImageEqZero.lean#L73-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasureComplementImageEqZero.lean#L73-L127

import Mathlib
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_7d.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureComplementImageEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr
open SmallUnit

theorem GlobalTheory.CompanionTheory.NullFr.exists_unit_small_module {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A] [MeasurableSpace A]
    [BorelSpace A] (md : Aˣ →* ℝ≥0) (hmd : IsHaarMod md) (f : A) (hfi : IsFieldIdem f)
    (hnd : NonDiscreteAt f) (ε : ℝ≥0) (hε : 0 < ε) (V : Set A) (hV : V ∈ 𝓝 (0 : A)) :
    ∃ u : Aˣ, (1 - f) * (u : A) = 1 - f ∧ f * (u : A) ∈ V ∧ md u < ε := by sorry
