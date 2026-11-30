-- Prove2me | Theorems.hex_d9.hex_29.Thm_Auto_gaussianDomination
-- name    : Auto.gaussianDomination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:06.903136+00:00
-- url     : https://prove2.me/theorems/d9295529-3276-59df-9f30-5fc1bf61691f
-- title:
--   Auto: gaussian Domination
-- statement:
--   **Proposition (Gaussian domination).**
--
--   Let
--   $N,s\in\mathbb{R}$, $N>1$, and $s>0$. Then
--
--   $$
--   \left\langle x\right\rangle^{N}_{(s)}  \le C_{\text{Gaussian domination}} 2^N   \sum_{m\in
--       {\mathbb{N}}}  2^{(1-N)m} \mathfrak{g}_{(2^ms)}(x),
--   $$
--
--   where $C_{\text{Gaussian domination}}=e^\pi$.
--
--   See also `Auto.gaussianDomination`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6626-L6655
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6626-L6655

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

theorem Auto.gaussianDomination (N s x : ℝ) (hN : 1 < N) (hs : 0 < s) :
    scaledBracketBumpReal N s x ≤
      C_gaussianDomination * Real.rpow 2 N *
        ∑' m : ℕ, Real.rpow 2 ((1 - N) * (m : ℝ)) *
          gaussianRescale ((2 : ℝ) ^ m * s) x := by sorry
