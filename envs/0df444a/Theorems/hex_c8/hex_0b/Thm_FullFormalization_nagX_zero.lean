-- Prove2me | Theorems.hex_c8.hex_0b.Thm_FullFormalization_nagX_zero
-- name    : FullFormalization.nagX_zero
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-09T05:34:48.392288+00:00
-- url     : https://prove2.me/theorems/c80b6441-ad21-4e58-beba-a19b3834c7d4
-- title:
--   Initial extrapolated iterate: $x_0 = x_{\mathrm{init}}$
-- statement:
--   The zero-th extrapolated iterate of the rational-momentum Nesterov method is the initial point:
--   $$ x_0 \;=\; x_{\mathrm{init}}, $$
--   for every function $f : E \to \mathbb{R}$, smoothness constant $L$ and starting vector $x_{\mathrm{init}}$; here $x_k$ is the extrapolated sequence of (3.2). Together with $y_0 = x_0$ this is the initialization of the method.
-- source:
--   《有理动量 Nesterov 紧界与半径归一化五算法共同最坏情形 — 可审计完整证明稿》 (manuscript, 2026-10-08), §3, algorithm statement, source lines 27-45 (initialization); Lean: FullFormalization.RationalNAG line 53

-- Generated from F:/20261008/FullFormalization\FullFormalization\RationalNAG.lean (Phase 3): skeleton subtraction, proof cut at
-- valStart (Stage 2), docstring stripped, declaration hoisted to top
-- level with its fully dotted name; body is `:= by sorry`.
/-
  FullFormalization.RationalNAG

  The rational-momentum Nesterov method, source section 3.

  Source lines 27-45 and 285-310:

      y_0 = x_0
      y_{k+1} = x_k - (1/L) ∇f(x_k)
      x_{k+1} = y_{k+1} + m_k (y_{k+1} - y_k),   m_k = k/(k+3),   k = 0, ..., N-1

  and the reported output is the **final extrapolated point `x_N`**
  (source line 46, emphasised).  This module defines exactly that two-sequence
  method and records the three relations (3.1), (3.2), (3.3) verbatim.

  There is no off-by-one shift anywhere: `nagX f L x₀ k` is `x_k` and
  `nagY f L x₀ k` is `y_k`, both indexed from `0`, and `nagPair … 0 = (x₀, x₀)`
  encodes `y_0 = x_0`.

  The proof variable `g_N = ∇f(x_N)` of source lines 312-319 is *not* part of
  this definition: the algorithm performs no gradient query at its output
  point.  `g_N` appears only inside `Certificate.lean`, as a free variable.
-/

import Mathlib
import Definitions.hex_ed.hex_bf.Def_Coefficients
import Definitions.hex_46.hex_ff.Def_FunctionClass
import Definitions.hex_6a.hex_9f.Def_RationalNAG

namespace FullFormalization

open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

























end FullFormalization

open FullFormalization

open scoped Gradient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

@[simp] theorem FullFormalization.nagX_zero (f : E → ℝ) (L : ℝ) (x₀ : E) : nagX f L x₀ 0 = x₀ := by sorry
