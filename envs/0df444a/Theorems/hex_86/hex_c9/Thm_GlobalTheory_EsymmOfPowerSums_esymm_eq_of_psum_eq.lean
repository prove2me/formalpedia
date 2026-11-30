-- Prove2me | Theorems.hex_86.hex_c9.Thm_GlobalTheory_EsymmOfPowerSums_esymm_eq_of_psum_eq
-- name    : GlobalTheory.EsymmOfPowerSums.esymm_eq_of_psum_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:08:23.229408+00:00
-- url     : https://prove2.me/theorems/86c901ab-1b70-4453-bf85-e72f8c85f8fb
-- title:
--   Esymm Of Power Sums: esymm eq of psum eq
-- statement:
--   The Esymm Of Power Sums construction uses the esymm eq of psum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EsymmEqOfPsumEq.lean#L7-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EsymmEqOfPsumEq.lean#L7-L32

import Mathlib
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EsymmEqOfPsumEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EsymmOfPowerSums
open MvPolynomial

theorem GlobalTheory.EsymmOfPowerSums.esymm_eq_of_psum_eq {d : ℕ} (a b : Fin d → ℂ)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ d → ∑ i : Fin d, a i ^ k = ∑ i : Fin d, b i ^ k) :
    ∀ k ≤ d, (MvPolynomial.aeval a : MvPolynomial (Fin d) ℂ → ℂ) (MvPolynomial.esymm (Fin d) ℂ k)
      = (MvPolynomial.aeval b : MvPolynomial (Fin d) ℂ → ℂ) (MvPolynomial.esymm (Fin d) ℂ k) := by sorry
