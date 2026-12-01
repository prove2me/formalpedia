-- Prove2me | Theorems.hex_5d.hex_61.Thm_PPADSIS_SubexpSIS_Compile_uniform_circuits
-- name    : PPADSIS.SubexpSIS.Compile.uniform_circuits
-- status  : Proved
-- author  : @arka
-- created : 2026-11-30T22:36:25.652066+00:00
-- url     : https://prove2.me/theorems/5d611170-6245-58f6-8c92-de06a00b6267
-- title:
--   Uniform polynomial-size circuits for polynomial-time functions
-- statement:
--   **Polynomial-time computable functions have uniformly generated polynomial-size circuits.** Let $f:\{0,1\}^*\to\{0,1\}^*$ be computed by a polynomial-time program $P$ of the published library `QuantumMaxCutFiniteNumericRuntime` (a Mathlib `FinTM2` stack machine over bits with a polynomial time bound, `PolyProgram id id f`). Then there are Boolean circuits $C_{n,m}$, with $n$ input wires and $m$ output wires, and a constant $c$, such that:
--
--   $$C_{n,m}(x)=f(x)\quad\text{for every } x\in\{0,1\}^n \text{ with } |f(x)|=m,\qquad |C_{n,m}|\le(n+m+2)^c,$$
--
--   each $C_{n,m}$ is well formed, and the description $\langle C_{n,m}\rangle$ is computable from $(1^n,1^m)$ in polynomial time (the library's `Automatic.Poly`, on a pair of unary lists).
--
--   This is the standard simulation of a time-$T$ machine by a circuit of size $\mathrm{poly}(T)$, in uniform form. It is used to build the circuits of the instance map $\mathsf R_1$ of Theorem 3.3 (the successor, predecessor and meter of the End-of-Metered-Line instance are polynomial-time functions compiled into circuits), and its non-uniform half is the circuit simulation behind the size bound of Lemma 4.2.
--
--   **Formalization Note** Circuits are this mission's `Circuit` (gates `const`, `not`, `and`, `or` in topological order), with size counting input wires and gates; the circuit's output length $m$ is a parameter, and correctness is required on inputs whose output has that length.
-- source:
--   Standard (Savage 1972; Pippenger–Fischer 1979); used in Arka Rai Choudhuri, PPAD Hardness from SIS, STOC 2027 submission (manuscript), Theorem 3.3 (p. 21) and Lemma 4.2 (p. 25)

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_aa.hex_7d.Def_PPADSIS_SubexpSIS_Circuit

namespace PPADSIS.SubexpSIS.Compile

theorem uniform_circuits {f : List Bool → List Bool} (P : OAI.MetricKMedian.Binary.PolyProgram id id f) :
    ∃ C : ℕ → ℕ → PPADSIS.SubexpSIS.Circuit,
      OAI.MetricKMedian.Binary.Automatic.Poly
        (fun u : List Unit × List Unit => (C u.1.length u.2.length).enc) ∧
      ∃ c : ℕ, ∀ n m : ℕ, (C n m).WF ∧ (C n m).nIn = n ∧ (C n m).outs.length = m ∧
        (C n m).size ≤ (n + m + 2) ^ c ∧
        ∀ x : List Bool, x.length = n → (f x).length = m → (C n m).eval x = f x := by sorry

end PPADSIS.SubexpSIS.Compile
