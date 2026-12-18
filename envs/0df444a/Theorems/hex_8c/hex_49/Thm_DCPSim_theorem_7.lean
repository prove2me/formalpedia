-- Prove2me | Theorems.hex_8c.hex_49.Thm_DCPSim_theorem_7
-- name    : DCPSim.theorem_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:22.364574+00:00
-- url     : https://prove2.me/theorems/8c4996fb-e6c9-5483-9e6f-b3a630bef48b
-- title:
--   Theorem 7 — iterative measurements under noise: DCP faults keep every $X$ measurement compatible, and every noisy branch is $\propto E\Pi_A\psi$
-- statement:
--   Consider a 3PP circuit on $n$ qubits: an initial product of $|0\rangle$ and $|+\rangle$ states followed by a list of Pauli, CNOT, $T$ and $T^\dagger$ gates, $Z(v)$ measurements, $X(m)$ measurements, and DCP corrections chosen as functions of the earlier outcomes (the only outcome-dependent operations). Suppose that every ideal $X$ measurement is either a compatible case (1) or deterministic: for every $X(m)$ measurement and every ideal (fault-free) branch reaching it with nonzero amplitude, the normalized ideal state is compatible of case (1) for $X(m)$ or is an eigenvector of $X(m)$. Then for every sequence of inserted DCP faults $F_0,F_1,\dots\in D_n$ (one before the first operation and one after each operation):
--   (i) on every nonzero noisy branch, every $X(m)$ measurement is compatible with the normalized noisy state and of case (1), (2a) or (2b);
--   (ii) on every nonzero noisy branch, the (unnormalized) state after any $Z$ or $X$ measurement is $c\,E\Pi_A\psi$ (6.20) with $c\in\mathbb C$, $E$ a DCP operator, $A\subseteq\operatorname{supp}\psi$ an affine space, and $\psi$ the state of a nonzero ideal branch after the same operations (its record may differ from the noisy one).
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
--   - reading: '|0⟩ and |+⟩ preparations' anywhere in the circuit (Definition 6) → all preparations at the start (initial state ⊗_{i∈P}|+⟩⊗_{i∉P}|0⟩); a fresh qubit prepared later is a qubit prepared at the start and left idle; reason: an idle prepared qubit is untouched by earlier operations, so the circuits are the same; earlier faults on it are further DCP faults, which the theorem allows (n is arbitrary, so reused qubits are modelled by fresh ones)
--   - reading: 'every ideal X measurement is either a compatible case (1) or deterministic' → for every record and every X(m) measurement step whose ideal unnormalized state is nonzero: (case (1) ∧ compatible) or X(m)-eigenvector; reason: the hypothesis is on ideal branches reaching the measurement with nonzero probability (pp. 18-19)
--   - reading: '|ψ⟩ is a nonzero ideal branch' in (6.20) → the ideal unnormalized state after the same number of operations along some record rec′ (not necessarily the noisy record), and it is nonzero; reason: the proof changes the outcome label (Z measurements: s ⊕ c; X measurements: an arbitrary s_0), PDF 18-19
--   - encoding: 'arbitrary inserted DCP faults'; '|ϕ⟩ ∝ EΠ_A|ψ⟩' → a fault F_t ∈ D_n before every operation and after the last (F_t = I means no fault); unnormalized noisy vector = c • E Π_A ψ; reason: every pattern of inserted faults is such a sequence; proportionality of nonzero vectors
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Theorem 7, p. 18

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_65.hex_5c.Def_DCPSim_State3PP
import Definitions.hex_a5.hex_cc.Def_DCPSim_Circuit

namespace DCPSim

/-- arXiv:2610.06811v1, Theorem 7, p. 18 (iterative measurements under noise). Consider a 3PP
circuit — preparations of `|0⟩` and `|+⟩` (made at the start), Pauli, CNOT, `T`, `T^†` gates,
`Z(v)` and `X(m)` measurements — in which the only outcome-dependent operations are DCP
corrections. Suppose that every ideal `X(m)` measurement is a compatible case (1) or
deterministic: on every ideal branch reaching it with nonzero probability, the (normalized)
ideal state is in case (1) for `X(m)` or is an eigenvector of `X(m)`. Then, for arbitrary DCP
faults inserted between the operations:
(i) on every nonzero noisy branch, every `X(m)` measurement is a compatible case (1), (2a) or
(2b) for the (normalized) noisy state;
(ii) on every nonzero noisy branch, the state after any measurement has the form
`ϕ ∝ EΠ_Aψ` (6.20) with `E` DCP, `A ⊆ supp ψ` an affine space and `ψ` a nonzero ideal branch
after the same operations (whose record may differ from the noisy one). -/
theorem theorem_7 {n : ℕ} (P : Finset (Fin n)) (ops : List (CircOp n))
    (hideal : ∀ (rec : ℕ → ZMod 2) (t : ℕ) (m : Bits n), ops[t]? = some (CircOp.measX m) →
      idealState P ops rec t ≠ 0 →
      (XCase1 (normalize (idealState P ops rec t)) m ∧
          MeasCompatible (Xs m) (normalize (idealState P ops rec t))) ∨
        IsXDeterministic (normalize (idealState P ops rec t)) m) :
    ∀ F : ℕ → ↥(DCPGroup n),
      (∀ (rec : ℕ → ZMod 2) (t : ℕ) (m : Bits n), ops[t]? = some (CircOp.measX m) →
        runState P ops (fun t => ((F t : (Mat n)ˣ) : Mat n)) rec t ≠ 0 →
        MeasCompatible (Xs m) (normalize (runState P ops (fun t => ((F t : (Mat n)ˣ) : Mat n)) rec t)) ∧
          (XCase1 (normalize (runState P ops (fun t => ((F t : (Mat n)ˣ) : Mat n)) rec t)) m ∨
            XCase2a (normalize (runState P ops (fun t => ((F t : (Mat n)ˣ) : Mat n)) rec t)) m ∨
            XCase2b (normalize (runState P ops (fun t => ((F t : (Mat n)ˣ) : Mat n)) rec t)) m)) ∧
      (∀ (rec : ℕ → ZMod 2) (t : ℕ),
        ((∃ v, ops[t]? = some (CircOp.measZ v)) ∨ (∃ m, ops[t]? = some (CircOp.measX m))) →
        runState P ops (fun t => ((F t : (Mat n)ˣ) : Mat n)) rec (t + 1) ≠ 0 →
        ∃ (rec' : ℕ → ZMod 2) (E : Mat n) (A : AffineSubspace (ZMod 2) (Bits n)) (c : ℂ),
          idealState P ops rec' (t + 1) ≠ 0 ∧ IsDCP E ∧
          (A : Set (Bits n)) ⊆ supp (idealState P ops rec' (t + 1)) ∧
          runState P ops (fun t => ((F t : (Mat n)ˣ) : Mat n)) rec (t + 1) =
            c • E.mulVec ((projSet (A : Set (Bits n))).mulVec (idealState P ops rec' (t + 1)))) := by sorry

end DCPSim
