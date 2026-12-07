-- Prove2me | Theorems.hex_b5.hex_a0.Thm_GlobalTheory_CompanionTheory_KFin_CompactStab_exists_unit_outer
-- name    : GlobalTheory.CompanionTheory.KFin.CompactStab.exists_unit_outer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:34:21.222481+00:00
-- url     : https://prove2.me/theorems/b5a06910-d70c-570d-9bf7-3812b0ca92d6
-- title:
--   Compact Stab: exists unit outer
-- statement:
--   The Compact Stab construction uses the exists unit outer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeStabilizerCompact.lean#L80-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeStabilizerCompact.lean#L80-L94

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_16.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeStabilizerCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.CompactStab
variable {R : Type} [CommRing R] {O : Subring R} {n : ℕ}

theorem GlobalTheory.CompanionTheory.KFin.CompactStab.exists_unit_outer (hden : ∀ a : R, ∃ s ∈ O, IsUnit s ∧ s * a ∈ O) {Λ : Submodule O (Fin n → R)}
    (hfg : Λ.FG) : ∃ w ∈ O, IsUnit w ∧ ∀ y ∈ Λ, ∀ i, w * y i ∈ O := by sorry
