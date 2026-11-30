-- Prove2me | Theorems.hex_6a.hex_69.Thm_GlobalTheory_CompanionTheory_MirFourier_FiniteInversion_dotProduct_mem_valBall
-- name    : GlobalTheory.CompanionTheory.MirFourier.FiniteInversion.dotProduct_mem_valBall
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:45:06.949133+00:00
-- url     : https://prove2.me/theorems/6a692979-41b0-587b-b812-22dfa120518f
-- title:
--   Finite Inversion: dot Product mem val Ball
-- statement:
--   The Finite Inversion construction uses the dot Product mem val Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelOfSmallBoxCharacter.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelOfSmallBoxCharacter.lean#L74-L77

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

theorem GlobalTheory.CompanionTheory.MirFourier.FiniteInversion.dotProduct_mem_valBall {n : ℕ} {m p : ℤ} {a x : Fin n → k} (ha : ∀ i, a i ∈ valBall k m)
    (hx : ∀ i, x i ∈ valBall k p) : a ⬝ᵥ x ∈ valBall k (m + p) := by sorry
