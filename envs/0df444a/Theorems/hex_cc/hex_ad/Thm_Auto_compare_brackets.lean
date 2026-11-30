-- Prove2me | Theorems.hex_cc.hex_ad.Thm_Auto_compare_brackets
-- name    : Auto.compare_brackets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:15:54.235028+00:00
-- url     : https://prove2.me/theorems/ccad2abd-154c-5cc6-999f-ad0ece69d1f8
-- title:
--   Auto: compare brackets
-- statement:
--   **Proposition.**
--
--   Let $0<\lambda\le\mu$ with $1\le\mu$ and let $\lambda|y|\le\mu|x|$. Then for every $s,N>0$,
--
--   $$
--   \mu^{-N}\langle x\rangle_{(s)}^N\le\lambda^{-N}\langle y\rangle_{(s)}^N.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6273-L6293
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6273-L6293

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.compare_brackets (N : ℝ) {lam mu s x y : ℝ}
    (hN : 0 < N) (hs : 0 < s) (hlam : 0 < lam) (hlammu : lam ≤ mu)
    (hmuone : 1 ≤ mu) (hxy : lam * |y| ≤ mu * |x|) :
    Real.rpow mu (-N) * scaledBracketBumpReal N s x ≤
      Real.rpow lam (-N) * scaledBracketBumpReal N s y := by sorry
