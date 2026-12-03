-- Prove2me | Theorems.hex_75.hex_f1.Thm_GlobalTheory_CompanionTheory_CTFin_QdetCoeff_coeff_mem_span_values
-- name    : GlobalTheory.CompanionTheory.CTFin.QdetCoeff.coeff_mem_span_values
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:28:16.039237+00:00
-- url     : https://prove2.me/theorems/75f13b07-6aec-5720-9004-da5a29b8683f
-- title:
--   Qdet Coeff: coeff mem span values
-- statement:
--   The Qdet Coeff construction uses the coeff mem span values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuantumDeterminantPolynomialCoefficients.lean#L8-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuantumDeterminantPolynomialCoefficients.lean#L8-L32

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_4b.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuantumDeterminantPolynomialCoefficients
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.QdetCoeff

theorem GlobalTheory.CompanionTheory.CTFin.QdetCoeff.coeff_mem_span_values {M : Type*} [AddCommGroup M] [Module ℂ M] (n : ℕ) (a : ℕ → M)
    (f : ℂ → M) (hf : ∀ u : ℂ, f u = ∑ k ∈ Finset.range (n + 1), u ^ k • a k) (k : ℕ) (hk : k ≤ n) :
    a k ∈ Submodule.span ℂ (Set.range f) := by sorry
