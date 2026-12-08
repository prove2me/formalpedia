-- Prove2me | Theorems.hex_84.hex_2a.Thm_QuantumLTF_Membership_Supplement_qht_fixed_point_high_branch_accuracy
-- name    : QuantumLTF.Membership.Supplement.qht_fixed_point_high_branch_accuracy
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T12:49:01.631878+00:00
-- url     : https://prove2.me/theorems/842a2110-50a4-5b99-adc0-87d04649adec
-- title:
--   Uniform dyadic error for the oscillatory Hermite branch
-- statement:
--   For the high-degree branch, bound the decoded word error of the bulk oscillator divided by the square-root amplitude denominator. The estimate combines accumulated fixed-point roundoff, the sine and cosine Taylor tails, and the arctangent tail after half-angle reduction. It is uniform over all supported degrees and clipped grid inputs.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, proof of Lemma 23

import Definitions.hex_76.hex_72.Def_Section5Verified_HermiteFixedPointProfile
import Definitions.hex_8d.hex_21.Def_Section5Verified_HermiteTaylorCoefficients
open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal HermiteIntegerEvaluator

theorem QuantumLTF.Membership.Supplement.qht_fixed_point_high_branch_accuracy (q p L N K k : ℕ) (γ : ℝ) (lam d u : ℤ)
    (D X C Z : ℝ) (hD : 1/2 ≤ D) (hd : 1/2 ≤ decode p d) (hdZ : |decode p d| ≤ 2*Z)
    (hu : |decode p u| ≤ 9/10) (hX : |X| ≤ 9/10)
    (hLam : 0 ≤ decode p lam) (hLamZ : decode p lam ≤ Z)
    (hZ : 1 ≤ Z) (hC : 1 ≤ C) (hCE : Real.exp 4 ≤ C) (hCT : factorialCoeff 4 L ≤ C)
    (hL : 8 ≤ L) (hp : (scale p:ℝ)⁻¹ ≤ 1/100)
    (hΔ : |decode p u-X| ≤ 12*Z*(scale p:ℝ)⁻¹)
    (hdErr : |decode p d-D| ≤ (scale p:ℝ)⁻¹) :
    let n := L+N
    let A := constants q p n K γ
    let ε := (scale p:ℝ)⁻¹
    let G := Real.sqrt (1-X^2)
    let g := squareRoot p (scale p-square p u)
    let t := ratio p u (scale p+g)
    let θ := multiply p lam (multiply p u g+2*arctanWord p A t)
    let ideal := decode p lam*(X*G+Real.arcsin X)
    let U := Z^2*((n:ℝ)+1)^2*ε
    let V := 10*Z*(81/100:ℝ)^n
    |decode p (ratio p (signedTrig p A k θ) (squareRoot p (multiply p d g)))-
      ((-1:ℝ)^(k/2)*(if k%2=0 then Real.cos ideal else Real.sin ideal))/Real.sqrt (D*G)| ≤ 6000*C*U+6*C*(1/2:ℝ)^N+6*V := by sorry
