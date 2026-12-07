-- Prove2me | Theorems.hex_88.hex_40.Thm_GlobalTheory_CompanionTheory_KFin_CompactStab_exists_smul_mem
-- name    : GlobalTheory.CompanionTheory.KFin.CompactStab.exists_smul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:34:31.523787+00:00
-- url     : https://prove2.me/theorems/88402661-996e-5dd7-8260-5aec6ca2a933
-- title:
--   Compact Stab: exists smul mem
-- statement:
--   The Compact Stab construction uses the exists smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeStabilizerCompact.lean#L34-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeStabilizerCompact.lean#L34-L55

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_16.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeStabilizerCompact
import Theorems.hex_2f.hex_82.Thm_Formalism_L2_Pj_FJ_exists_smul_mem
import Theorems.hex_1a.hex_bb.Thm_GlobalTheory_ExtensionResolution_exists_smul_mem
import Theorems.hex_c8.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_exists_smul_mem
import Theorems.hex_82.hex_1c.Thm_UpperTheory_Reformulated_B_LocalSituation_exists_smul_mem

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

theorem GlobalTheory.CompanionTheory.KFin.CompactStab.exists_smul_mem (hden : ∀ a : R, ∃ s ∈ O, IsUnit s ∧ s * a ∈ O) {Λ : Submodule O (Fin n → R)}
    (hs : Submodule.span R (Λ : Set (Fin n → R)) = ⊤) (x : Fin n → R) : ∃ s ∈ O, IsUnit s ∧ s • x ∈ Λ := by sorry
