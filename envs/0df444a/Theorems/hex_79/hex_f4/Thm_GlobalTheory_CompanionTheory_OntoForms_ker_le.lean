-- Prove2me | Theorems.hex_79.hex_f4.Thm_GlobalTheory_CompanionTheory_OntoForms_ker_le
-- name    : GlobalTheory.CompanionTheory.OntoForms.ker_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:22.087853+00:00
-- url     : https://prove2.me/theorems/79f44025-bea6-5cb6-85b1-4ab5b7b46675
-- title:
--   Onto Forms: ker le
-- statement:
--   The Onto Forms construction uses the ker le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L153-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OntoFormLaws.lean#L153-L181

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoForms
open exteriorPower

theorem GlobalTheory.CompanionTheory.OntoForms.ker_le (K A B : Type*) [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B] (hs : Function.Surjective (algebraMap A B))
    (L : Submodule A Ω[A⁄K])
    (h1 : ∀ i, algebraMap A B i = 0 → KaehlerDifferential.D K A i ∈ L)
    (h2 : ∀ c, algebraMap A B c = 0 → ∀ w : Ω[A⁄K], c • w ∈ L) :
    LinearMap.ker (KaehlerDifferential.map K K A B) ≤ L := by sorry
