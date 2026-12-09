-- Prove2me | Theorems.hex_5e.hex_79.Thm_GlobalTheory_CompanionTheory_CTFin_MonicCofin_exists_finiteDimensional_sub_mem
-- name    : GlobalTheory.CompanionTheory.CTFin.MonicCofin.exists_finiteDimensional_sub_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T00:28:38.397945+00:00
-- url     : https://prove2.me/theorems/5e799d81-b7c4-5afa-be4e-fe15985580cc
-- title:
--   Monic Cofin: exists finite Dimensional sub mem
-- statement:
--   The Monic Cofin construction uses the exists finite Dimensional sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CofiniteOfCapelliMonic.lean#L13-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CofiniteOfCapelliMonic.lean#L13-L43

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_a9.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AutomorphicFormsFiniteGLOfGenFin
import Definitions.hex_0d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCentreAnnihilatorCompatibleMaps
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_4d.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofiniteOfCapelliMonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.MonicCofin

theorem GlobalTheory.CompanionTheory.CTFin.MonicCofin.exists_finiteDimensional_sub_mem {C : Type*} [CommRing C] [Algebra ℂ C] (I : Ideal C) {s : Set C}
    (hs : s.Finite) (hgen : Algebra.adjoin ℂ s = ⊤) (hq : ∀ x ∈ s, ∃ q : ℂ[X], q.Monic ∧ aeval x q ∈ I) :
    ∃ V : Submodule ℂ C, FiniteDimensional ℂ V ∧ ∀ z : C, ∃ v ∈ V, z - v ∈ I := by sorry
