-- Prove2me | Theorems.hex_68.hex_be.Thm_NoisyStorageOT_instrument_branch_bias
-- name    : NoisyStorageOT.instrument_branch_bias
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:30:21.96786+00:00
-- url     : https://prove2.me/theorems/68be66eb-dc9c-5d08-88ff-712226aee96b
-- title:
--   Binary guessing biases after refinement to single Kraus branches
-- statement:
--   Refine the classical instrument flag to include the Kraus index. The half-traces of the effects are normalized weights. Their normalized X and Z components lie in the unit disk. The two guessing probabilities are bounded by the corresponding weighted maxima of the classical bias and the depolarized spectral bias.
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3. Single-branch Helstrom and two-by-two spectral estimate for Appendix B. Discarding the extra flag can only reduce guessing success.

import Mathlib
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_9e.hex_4c.Def_NoisyStorageOT_Depolarizing

open NoisyStorageOT Matrix
open scoped Kronecker ComplexOrder

theorem NoisyStorageOT.instrument_branch_bias (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {K J : Type} [Fintype K] [DecidableEq K] [Fintype J]
    (A : K → J → Matrix (Fin 2) (Fin 2) ℂ) (hA : IsInstrument A) :
    ∃ w x z : K → J → ℝ, (∀ k j, 0 ≤ w k j) ∧ (∑ k, ∑ j, w k j) = 1 ∧
      (∀ k j, (x k j)^2 + (z k j)^2 ≤ 1) ∧
      ∀ M : Bool → Matrix (K × Fin 2) (K × Fin 2) ℂ, IsPOVM M →
        (|(∑ h : Bool, ((M h) * ((1/2 : ℂ) • depolAttack r A (bb84 h .plus))).trace.re)| ≤
          (1 + ∑ k, ∑ j, w k j * max |z k j| (r * Real.sqrt (1-(x k j)^2)))/2) ∧
        (|(∑ h : Bool, ((M h) * ((1/2 : ℂ) • depolAttack r A (bb84 h .cross))).trace.re)| ≤
          (1 + ∑ k, ∑ j, w k j * max |x k j| (r * Real.sqrt (1-(z k j)^2)))/2) := by sorry
