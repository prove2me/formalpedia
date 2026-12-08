-- Prove2me | Theorems.hex_c1.hex_2c.Thm_QuantumLTF_Membership_Supplement_qht_fixed_point_low_branch_accuracy
-- name    : QuantumLTF.Membership.Supplement.qht_fixed_point_low_branch_accuracy
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T12:48:52.725198+00:00
-- url     : https://prove2.me/theorems/c12c31e7-5fa5-568e-a887-698d73b77d19
-- title:
--   Uniform dyadic error for the low-degree Hermite branch
-- statement:
--   For degrees below the fixed cutoff, the evaluator multiplies a finite Hermite polynomial by a Taylor approximation to the Gaussian. Bound the decoded word error by the sum of the fixed-point roundoff term, which scales with grid size and the Taylor length, and the geometric Taylor tail. The constants are uniform over all low degrees and legal grid inputs.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, proof of Lemma 23

import Definitions.hex_76.hex_72.Def_Section5Verified_HermiteFixedPointProfile
import Definitions.hex_8d.hex_21.Def_Section5Verified_HermiteTaylorCoefficients
open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal HermiteIntegerEvaluator

theorem QuantumLTF.Membership.Supplement.qht_fixed_point_low_branch_accuracy (q p L N K k : ℕ) (γ : ℝ) (lam u : ℤ)
    (X C Z : ℝ) (hLam : 0 ≤ lam) (hLam' : decode p lam = bulkLambda k) (hk : k < K)
    (hu : |decode p u| ≤ 9/10) (hX : |X| ≤ 9/10) (hL : (2:ℝ)*(K+1) ≤ L)
    (hp : (scale p:ℝ)⁻¹ ≤ 1/100)
    (hC : 1 ≤ C) (hK : (K:ℝ)+1 ≤ C) (hCZ : 1 ≤ Z)
    (hCexp : Real.exp ((K:ℝ)+1) ≤ C) (hCT : factorialCoeff ((K:ℝ)+1) L ≤ C)
    (hCoeff : ((List.ofFn (fun j : Fin (k+1) => realLowCoefficient k j.val)).map abs).sum ≤ C)
    (hΔ : |decode p u-X| ≤ 12*Z*(scale p:ℝ)⁻¹) :
    let n := L+N
    let A := constants q p n K γ
    let ε := (scale p:ℝ)⁻¹
    let U := Z^2*((n:ℝ)+1)^2*ε
    let τ := (1/2:ℝ)^N
    let v := -(multiply p lam (square p u))/((K+1:ℕ):ℤ)
    30*C^2*U+2*C*τ ≤ 1 →
    |decode p (multiply p (horner p u (A.lowCoefficients k)) (horner p v A.expCoefficients)) -
      section5_hermite_wave k (2*Real.sqrt (bulkLambda k)*X)| ≤ 60*C^3*U+2*C^2*τ := by sorry
