-- Prove2me | Theorems.hex_cd.hex_6e.Thm_BallTrial_certified_modulus_one
-- name    : BallTrial.certified_modulus_one
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:18:19.489653+00:00
-- url     : https://prove2.me/theorems/cd6ecd46-36cf-5c58-a60f-ce9050ea6d82
-- title:
--   A certified zeta and modulus-one Dirichlet ball in the high rectangle
-- statement:
--   Assume the stated general Euler–Maclaurin error enclosure and derivative bound for the Riemann zeta function on unit-height rectangles. In the rectangle $J=[3/4,1]+i[9{,}999{,}999+1/4,10{,}000{,}000]$, let $c,s\in J$, with rational coordinates for $c$, and take a rational radius $r$ with $|s-c|<r$. Let $A=\mathrm{EM}_{K,N}(c)$ be the finite Euler–Maclaurin approximation and let $E_{K,N}$ be its stated rational error bound, for integers $K,N\geq 1$. If
--
--   $$
--   160000032\,r+E_{K,N}<|A|,
--   $$
--
--   then both $\zeta(s)$ and $L(s,\chi)$ are nonzero for a Dirichlet character $\chi$ of modulus one. This is the local inference from a ball certificate to pointwise nonvanishing.
-- source:
--   Prove2Me paired ball-margin trial for the open certificate https://prove2.me/theorems/458479ec-80ed-41ca-9e08-9f4753b887b0. Uses the published Euler–Maclaurin definition https://prove2.me/definitions/bf7f2237-7870-438b-9f04-5080801864a9.

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Definitions.hex_bf.hex_7f.Def_ArdaRH65K_Turing121_EMZetaHigh

open Set Complex ZetaReflection.EMHigh

theorem BallTrial.certified_modulus_one (enclosure : ∀ (n k K N : ℕ), 1 ≤ K → 1 ≤ N →
    let margin : ℝ := 1 / ((k : ℝ) + 3)
    let left : ℝ := 1 / 2 + margin
    let bottom : ℝ := (100000 : ℝ) + n + margin
    let top : ℝ := (100000 : ℝ) + n + 1
    ∀ s ∈ Complex.reProdIm (Set.Icc left 1) (Set.Icc bottom top),
      ‖riemannZeta s - ZetaReflection.EMHigh.emFinite K s N‖ ≤
        ((((100002 + n + 2 * K : ℕ) : ℚ) ^ (2 * K + 1) /
          (3 * 6 ^ (2 * K) * (N : ℚ) ^ (2 * K)) : ℚ) : ℝ))
    (derivative : ∀ (n k : ℕ),
    let margin : ℝ := 1 / ((k : ℝ) + 3)
    let left : ℝ := 1 / 2 + margin
    let bottom : ℝ := (100000 : ℝ) + n + margin
    let top : ℝ := (100000 : ℝ) + n + 1
    ∀ s ∈ Complex.reProdIm (Set.Icc left 1) (Set.Icc bottom top),
      ‖deriv riemannZeta s‖ ≤ (16 : ℝ) * (100003 + n))
    (χ : DirichletCharacter ℂ 1) (K N : ℕ) (hK : 1 ≤ K) (hN : 1 ≤ N)
    (p : ℚ × ℚ) (r : ℚ) (s : ℂ) :
    let J : Set ℂ := reProdIm (Icc (3 / 4) 1) (Icc (9999999 + 1 / 4) 10000000)
    let c : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩
    let e : ℚ := ((100002 + 9899999 + 2 * K : ℕ) : ℚ) ^ (2 * K + 1) / (3 * 6 ^ (2 * K) * (N : ℚ) ^ (2 * K))
    c ∈ J → s ∈ J → dist s c < (r : ℝ) →
      ((160000032 * r + e : ℚ) : ℝ) < ‖emFinite K c N‖ →
      riemannZeta s ≠ 0 ∧ χ.LFunction s ≠ 0 := by sorry
