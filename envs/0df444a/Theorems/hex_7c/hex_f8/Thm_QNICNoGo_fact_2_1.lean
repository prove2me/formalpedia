-- Prove2me | Theorems.hex_7c.hex_f8.Thm_QNICNoGo_fact_2_1
-- name    : QNICNoGo.fact_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:19.986586+00:00
-- url     : https://prove2.me/theorems/7cf80309-bf8e-5833-a896-34898aba857e
-- title:
--   Fact 2.1: $\mathrm{Tr}[X_+]=\frac12(\|X\|_1+\mathrm{Tr}[X])$
-- statement:
--   Let $X$ be a Hermitian operator on a finite-dimensional register and $X_+$ its positive part (Definition 2.2). Then
--   $$\mathrm{Tr}[X_+]=\tfrac12\big(\|X\|_1+\mathrm{Tr}[X]\big).$$
--   This expresses the weight of the positive part through the trace norm; it is a basic tool of the operator-theoretic arguments of the paper.
--
--   Differences from the source:
--   - encoding: traces of the operators in the statement (real numbers) → real parts of the complex traces; reason: the traces in question are traces of products of positive operators, hence real; same values
-- source:
--   Spooner, Tromanhauser, On Removing Interaction from Quantum Proofs, arXiv:2609.38387v1, Fact 2.1, p. 7

import Definitions.hex_1b.hex_fb.Def_QNICNoGo_Linear

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QNICNoGo

/-- **Fact 2.1** (p. 7). For a Hermitian operator `X`, `Tr[X₊] = (‖X‖₁ + Tr[X])/2`. -/
theorem fact_2_1 {a : Type} [Fintype a] [DecidableEq a] (X : Matrix a a ℂ)
    (hX : X.IsHermitian) :
    (posPart X hX).trace.re = (traceNorm X + X.trace.re) / 2 := by sorry

end QNICNoGo
