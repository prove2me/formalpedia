-- Prove2me | Theorems.hex_58.hex_31.Thm_QACTC0_corollary_16
-- name    : QACTC0.corollary_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:20:32.332111+00:00
-- url     : https://prove2.me/theorems/58317781-170d-5297-a8ac-b78283739f42
-- title:
--   Corollary 16 — $\mathsf{SymAC}^0\subseteq\mathsf{EQAC}^0$
-- statement:
--   **Corollary 16.** Every family $f=(f_n)$ of symmetric Boolean functions in $\mathsf{AC}^0$ is in $\mathsf{EQAC}^0$: it is computed exactly, from $|0\rangle$ ancillas, by constant-depth QAC circuits on polynomially many qubits.
--
--   Differences from the source:
--   - encoding: a Boolean function $f:\{0,1\}^n\to\{0,1\}$ in a constant-depth polynomial-size statement → a family `f : (n : ℕ) → (Fin n → Bool) → Bool`, constants chosen before $n$; reason: standing assumption of the paper (pp. 8–10); same instances
--   - encoding: $\mathsf{SymAC}^0$, $\mathsf{EQAC}^0$ → symmetric families with `InAC0` (constant-depth polynomial-size $\{\neg,\mathrm{AND},\mathrm{OR}\}$ circuits) and `InEQAC0`; reason: the paper's classes (pp. 9–10, 13)
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, Corollary 16, p. 14

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_48.hex_f5.Def_QACTC0_BoolCircuit

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

namespace QACTC0

/-- **Corollary 16** (arXiv:2601.03243v1, p. 14). `SymAC⁰ ⊆ EQAC⁰`: every family of symmetric Boolean
functions computable in `AC⁰` is exactly computable by constant-depth polynomial-size QAC
circuits. -/
theorem corollary_16 (f : (n : ℕ) → (Fin n → Bool) → Bool) (hsym : ∀ n, IsSymmetric (f n))
    (hf : InAC0 f) : InEQAC0 f := by sorry

end QACTC0
