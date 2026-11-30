-- Prove2me | Theorems.hex_49.hex_c5.Thm_GlobalTheory_CompanionTheory_MirFourier_FiniteInversion_ev_eq_one
-- name    : GlobalTheory.CompanionTheory.MirFourier.FiniteInversion.ev_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:45:10.081051+00:00
-- url     : https://prove2.me/theorems/49c5bf8d-8990-5416-badb-d524530a4aa3
-- title:
--   Finite Inversion: ev eq one
-- statement:
--   The Finite Inversion construction uses the ev eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelOfSmallBoxCharacter.lean#L109-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelOfSmallBoxCharacter.lean#L109-L112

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
variable (ψ)

theorem GlobalTheory.CompanionTheory.MirFourier.FiniteInversion.ev_eq_one {n : ℕ} {x a : Multiplicative (Fin n → k)} (h : chi k ψ a.toAdd x = 1) :
    ev ψ x a = 1 := by sorry
