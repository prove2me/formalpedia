-- Prove2me | Theorems.hex_d5.hex_69.Thm_QLSSimOpt_proposition_4_5
-- name    : QLSSimOpt.proposition_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:13.639271+00:00
-- url     : https://prove2.me/theorems/d5690a98-c91c-5baa-8888-e1d45a838ec9
-- title:
--   Proposition 4.5 — the input-reflection transducer S°_e(I ⊕ R_e) with catalyst ξ; controlled R_e = 2 vector queries + O(n+1) gates
-- statement:
--   (1) For every finite-dimensional space, every vector $e$ and every $\xi$, with $S^\circ_e$ the exchange of the public and private copies and $R_e=2|e\rangle\langle e|-I$: $S^\circ_e(I\oplus R_e)(\xi\oplus\xi)=R_e\xi\oplus\xi$, so $\xi$ is a catalyst with $R_e$-query complexity $L_e(\xi)=\|\xi\|^2$.
--   (2) There is an absolute $C$ such that for every $d\ge1$ and $a$ there are an oracle circuit with **exactly two** vector queries, no matrix query, at most $C(n+1)$ extra gates ($n=\lceil\log_2 d\rceil$) and at most $C$ clean ancillas that implements the controlled $R_e$ on $G\otimes D$, $e=|1\rangle_G|b\rangle_D$, for every unit $b$ and every $U_b$ with $U_b|0\rangle=|b\rangle$; and a gate-only circuit with at most $C$ extra gates implementing the controlled $S^\circ_e$ (a controlled flip of the label qubit).
--
--   Differences from the source:
--   - generalization: e = |1⟩_G|b⟩_D in the catalyst identity → any vector e of any finite-dimensional space; reason: the identity S_e(ξ ⊕ ξ) = R_eξ ⊕ ξ uses nothing about e; the paper's e is an instance
--   - reading: O(·) / Ω(·) bounds and "absolute constant" → one absolute constant (C > 0, or c > 0 for Ω) chosen before every parameter and before the instance; reason: standard absolute-constant reading of the asymptotic notation (pp. 6-33); never a per-parameter constant
--   - encoding: R_e on the qubit register G ⊗ D → 2|e⟩⟨e| − I on all 2 + n qubits, e embedded with zero padding; reason: this is the operator (I_G ⊗ U_b)(2|1⟩⟨1|_G ⊗ |0⟩⟨0|_D − I)(I_G ⊗ U_b†) of the proof (p. 16)
--   - reading: C^d stored on a ⌈log₂ d⌉-qubit data register with zero amplitudes on unused basis states (§2.1, p. 6); Definition 2.1 for d not a power of two left implicit → `dataEmb d` places index j at the bit string of j; `IsBlockEncOn`: U unitary, α > 0, δ ≥ 0, the signal-zero block maps the embedded C^d and the unused basis states each into itself, and ‖A − α·(block on C^d)‖ ≤ δ; `IsStatePrepOn`: U_b|0ⁿ⟩ = |b⟩ zero-padded; reason: the paper does not say what the block does on padding states; for d = 2ⁿ the invariance clause is empty and this is literally Definition 2.1 and Problem 2.2
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Proposition 4.5, p. 15

import Mathlib
import Definitions.hex_d8.hex_c1.Def_QLSSimOpt_QueryModel
import Definitions.hex_b7.hex_6f.Def_QLSSimOpt_Transducer

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Proposition 4.5 (input-reflection transducer), arXiv:2609.33686v1, pp. 15–16. With `S°_e` the
exchange of the public and private labels, `S_e = S°_e(I ⊕ R_e)` satisfies
`S_e(ξ ⊕ ξ) = R_eξ ⊕ ξ` for every public `ξ` (catalyst `ξ`, `R_e`-query complexity `‖ξ‖²`), for every
vector `e` and `R_e = 2|e⟩⟨e| − I`. On qubits: there is an absolute `C` such that for every `d` a
circuit with exactly two vector queries, no matrix query, at most `C(n + 1)` extra gates
(`n = ⌈log₂ d⌉`) and at most `C` clean ancillas implements the controlled `R_e`,
`e = |1⟩_G|b⟩_D`, for every unit `b` and every `U_b` with `U_b|0⟩ = |b⟩`; and a circuit of at most
`C` extra gates implements the controlled `S°_e` (a controlled flip of the label qubit). -/
theorem proposition_4_5 :
    (∀ {γ : Type} [Fintype γ] [DecidableEq γ] (e ξ : EuclideanSpace ℂ γ),
        act (swapWork * privOracle (reflAbout e)) (embed2 ξ ξ) = embed2 (act (reflAbout e) ξ) ξ) ∧
    (∃ C : ℕ, ∀ d a : ℕ, 1 ≤ d →
      ∃ (r : ℕ) (c : QLSCircuit a (Nat.clog 2 d) ((1 + (2 + Nat.clog 2 d)) + r))
        (cS : OracleCircuit Empty Empty.elim ((1 + 1) + r)),
        r ≤ C ∧ c.queries .vec = 2 ∧ c.queries .mat = 0 ∧ c.gates ≤ C * (Nat.clog 2 d + 1) ∧
        cS.gates ≤ C ∧
        ImplementsClean (cS.mat fun o => o.elim)
          (ctrlMat (Matrix.of fun x y : Qubits 1 => if x = y then (0 : ℂ) else 1)) ∧
        ∀ (b : EuclideanSpace ℂ (Fin d))
          (UA : Matrix (Qubits a × Qubits (Nat.clog 2 d)) (Qubits a × Qubits (Nat.clog 2 d)) ℂ)
          (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ),
          ‖b‖ = 1 → IsStatePrepOn (dataEmb d) Ub b →
            ImplementsClean (c.mat (qlsOrc UA Ub))
              (ctrlMat (reflAbout (embedVec (gdEmb d) (inputE b))))) := by sorry

end QLSSimOpt
