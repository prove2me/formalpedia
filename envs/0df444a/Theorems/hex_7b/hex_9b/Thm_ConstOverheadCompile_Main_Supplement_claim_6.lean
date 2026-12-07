-- Prove2me | Theorems.hex_7b.hex_9b.Thm_ConstOverheadCompile_Main_Supplement_claim_6
-- name    : ConstOverheadCompile.Main.Supplement.claim_6
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-06T20:40:45.779522+00:00
-- url     : https://prove2.me/theorems/7b9b1350-ce18-5cd9-8a23-44007f3e41c3
-- title:
--   Claim 6 — randomized grid rounding has quadratic diamond-norm error
-- statement:
--   Let $D\ge1$, $h=2\pi/D$, $\theta=(j+p)h$ and $0\le p<1$. Choose $R(jh)$ with probability $1-p$, and $R((j+1)h)$ with probability $p$. The diamond norm of the difference between this mixture of channels and conjugation by $R(\theta)$ is at most $C/D^2$ for one absolute $C$. The Lean statement mixes the channels after conjugation and tests against arbitrary reference systems. Periodicity allows $j$ to range over all integers, including the wrap-around cell.
-- source:
--   Zhang, Tan, Kothari, Gosset and Gidney, Quantum circuit compilation with constant overhead, STOC 2027 submission 397. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/397.pdf §3, pp. 8–9, Eqs. (18)–(21).

import Mathlib
import Definitions.hex_d5.hex_8b.Def_ConstOverheadCompile_Main_Supplement_TCount

namespace ConstOverheadCompile.Main.Supplement

open QAlgorithms ConstOverheadCompile.Main

theorem claim_6 :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 1 ≤ D → ∀ j : ℤ, ∀ p : ℝ, 0 ≤ p → p < 1 →
      let h := 2 * Real.pi / (D : ℝ)
      DiamondClose (fun m ρ =>
        (((1 - p : ℝ) : ℂ) • (rotCircuit ((j : ℝ) * h)).channelRef m ρ) +
        ((p : ℂ) • (rotCircuit (((j : ℝ) + 1) * h)).channelRef m ρ))
        (rotCircuit (((j : ℝ) + p) * h)).channelRef (C / (D : ℝ) ^ 2) := by sorry

end ConstOverheadCompile.Main.Supplement
