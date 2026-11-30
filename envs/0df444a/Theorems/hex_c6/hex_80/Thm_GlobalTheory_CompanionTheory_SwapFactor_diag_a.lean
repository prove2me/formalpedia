-- Prove2me | Theorems.hex_c6.hex_80.Thm_GlobalTheory_CompanionTheory_SwapFactor_diag_a
-- name    : GlobalTheory.CompanionTheory.SwapFactor.diag_a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:24:41.522808+00:00
-- url     : https://prove2.me/theorems/c680eca7-e93d-5018-a61c-8757f8811638
-- title:
--   Swap Factor: diag a
-- statement:
--   The Swap Factor construction uses the diag a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleReflectionRootBorelDecomp.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleReflectionRootBorelDecomp.lean#L91-L95

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_8d.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleReflectionRootBorelDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapFactor
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {σ : L →+* L}

theorem GlobalTheory.CompanionTheory.SwapFactor.diag_a (hσ : ∀ x, σ (σ x) = x) (a : ℕ) (h : 2 * (a + 2) ≤ n) (x : L) (hx : x ≠ 0) (hk : a < n) :
    (((rootHom σ hσ a h (betaU x hx) : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) ⟨a, hk⟩ ⟨a, hk⟩ = -x⁻¹ := by sorry
