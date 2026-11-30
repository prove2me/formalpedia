-- Prove2me | Theorems.hex_86.hex_f2.Thm_GlobalTheory_CompanionTheory_MirFourier_FiniteInversion_isOpen_ker_chiOn
-- name    : GlobalTheory.CompanionTheory.MirFourier.FiniteInversion.isOpen_ker_chiOn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:44:03.923791+00:00
-- url     : https://prove2.me/theorems/86f2269b-c48b-56c7-9d10-33a4c337db7f
-- title:
--   Finite Inversion: is Open ker chi On
-- statement:
--   The Finite Inversion construction uses the is Open ker chi On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelOfSmallBoxCharacter.lean#L87-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelOfSmallBoxCharacter.lean#L87-L97

import Mathlib
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Definitions.hex_de.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelOfSmallBoxCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix GlobalTheory.CompanionTheory.MirFourier
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.MirFourier.FiniteInversion
open GlobalTheory.CompanionTheory.TwistedAverage
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle}

theorem GlobalTheory.CompanionTheory.MirFourier.FiniteInversion.isOpen_ker_chiOn (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {n : ℕ} (a : Fin n → k)
    (L : Subgroup (Multiplicative (Fin n → k))) : IsOpen ((chiOn k ψ a L).ker : Set L) := by sorry
