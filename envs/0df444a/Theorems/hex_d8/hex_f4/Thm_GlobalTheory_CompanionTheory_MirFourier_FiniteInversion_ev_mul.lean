-- Prove2me | Theorems.hex_d8.hex_f4.Thm_GlobalTheory_CompanionTheory_MirFourier_FiniteInversion_ev_mul
-- name    : GlobalTheory.CompanionTheory.MirFourier.FiniteInversion.ev_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:45:14.715381+00:00
-- url     : https://prove2.me/theorems/d8f4b87c-961c-51c7-a0a2-4c6dae44cbfb
-- title:
--   Finite Inversion: ev mul
-- statement:
--   The Finite Inversion construction uses the ev mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelOfSmallBoxCharacter.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelOfSmallBoxCharacter.lean#L104-L107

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

theorem GlobalTheory.CompanionTheory.MirFourier.FiniteInversion.ev_mul {n : ℕ} (x a b : Multiplicative (Fin n → k)) :
    ev ψ x (a * b) = ev ψ x a * ev ψ x b := by sorry
