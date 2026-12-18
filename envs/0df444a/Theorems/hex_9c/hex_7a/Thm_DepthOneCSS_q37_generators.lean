-- Prove2me | Theorems.hex_9c.hex_7a.Thm_DepthOneCSS_q37_generators
-- name    : DepthOneCSS.q37_generators
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:18:53.560052+00:00
-- url     : https://prove2.me/theorems/9c7a9525-57e0-5979-bb03-d57680c4dc6c
-- title:
--   Generators of $Q_{37}$ — $\bar T^\dagger$, $\sqrt{\bar X}^\dagger$, CNOT layers generate the Clifford group, $\bar T^\dagger$ completes a universal set, each layer corrects one faulty gate
-- statement:
--   Let $Q_{37}$ be the code of Table IV with logical basis fixed by $\bar X=X_{2,3,5,6,7,17,22}$ (Eq. (B3)).
--
--   1. The parity layer $\prod_{i=1}^{15}T(F_i)$ — the sets $F_i$ of Eq. (B1), seven of three and eight of two qubits — preserves $Q_{37}$ and implements $\bar T^\dagger$ up to a global phase; its square implements $\bar S^\dagger$.
--   2. The layer of $\sqrt X(L)$ on the seven pairwise disjoint line triples (Eq. (B5)) preserves $Q_{37}$ and implements $\sqrt{\bar X}^\dagger$. The seed supports of these triples (the seed qubits whose sets $F_i$ they meet) are the seven lines of the Fano plane $\Pi=\{1,\dots,7\}$ formed by seven seed qubits.
--   3. Bitwise CNOT between two blocks preserves $Q_{37}\otimes Q_{37}$ and implements CNOT.
--   4. $H\propto S^\dagger\sqrt X^\dagger S^\dagger$.
--   5. For every number $N\ge1$ of logical qubits, $\bar S^\dagger$ and $\sqrt{\bar X}^\dagger$ on any qubit and CNOT between any two generate the $N$-qubit Clifford group modulo phases (and are Clifford), and together with $\bar T^\dagger$ on any qubit they generate, with the global phases, a dense subgroup of the unitary group (universality, dense in $PU(2^N)$).
--   6. The parity layer and the line layer have $d_{\mathrm{part}}=3$ and bitwise CNOT has $d_{\mathrm{part}}=7$, and for each of the three partitions arbitrary errors on any one part satisfy the Knill–Laflamme conditions: every generating layer corrects one arbitrary faulty native gate.
--
--   Differences from the source:
--   - encoding: qubits labelled 1, …, n → index i : Fin n is qubit i + 1 (lab, labSet, qb); reason: Lean convention, no instance changes
--   - encoding: Q37, the code obtained from lift:ghz37 by the 304-CNOT final circuit (not listed) → q37: the positive CSS code whose stabilizer spaces are spanned by the 18 + 18 checks of Table IV, transcribed from the page image (p. 22); reason: the paper states that the final circuit reproduces exactly the stabilizer spaces of Table IV; the circuit itself is not printed
--   - encoding: implements Ū up to a global phase in the fixed logical basis → ImplementsUpToPhase: U|λ̄⟩ = c ∑_μ Ū_{μλ}|μ̄⟩ with |c| = 1, |λ̄⟩ the (unnormalized) uniform superposition over the coset ∑_j λ_j x̄_j + S_X; reason: the standard CSS logical basis fixed by the logical X representatives; normalization is common to all basis states
--   - reading: 'these layers generate the logical Clifford group, and T̄† completes a universal set' → for every N ≥ 1: the set {S̄†_j, √X̄†_j, CNOT_jk} consists of Clifford unitaries and every N-qubit Clifford unitary is a phase times an element of the group it generates; with T̄†_j added, the generated group times the global phases is dense in the unitary group (dense image in PU(2^N)); reason: S̄† is the logical action of the square of the parity layer; logical gates act modulo phases (standing assumption of p. 3); this is the BRIEF's planned reading
--   - reading: 'every generating layer corrects one arbitrary faulty native gate' → the Knill–Laflamme conditions for all operators supported on one part of each layer's partition (KLCorrectable … (errorsOnParts B 1)); reason: a faulty native gate may apply an arbitrary error to its whole support (p. 3)
--   - encoding: bitwise CNOT between two blocks implements CNOT → block 1 (inl) controls block 2 (inr), code Q37 ⊗ Q37 with logical X supports (X̄, 0), (0, X̄); Ū = CNOT(0 → 1); reason: the logical basis of two blocks is the product of the single-block bases
-- source:
--   arXiv:2610.06730v1, Generators of Q37 (Section V, PDF 10), p. 10

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_5a.hex_79.Def_DepthOneCSS_Clifford
import Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Generators of `Q37` (Sec. V, p. 10; Appendix B 3, pp. 20-21) — goal. `Q37` has four depth-one
generating layers. The parity layer `∏_i T(F_i)` (seven three-qubit and eight two-qubit gates)
implements `T̄†` and its square `S̄†`; the layer of `√X(L)` on seven disjoint triples implements
`√X̄†`, and the seed supports of these triples (the sets `F_i` they meet) are the seven lines of the
Fano plane `Π` formed by seed qubits `1, …, 7`; bitwise CNOT between two blocks implements CNOT (all up to global phase, in the logical
basis of Eq. (B3)). Since `H̄ ∝ S̄† √X̄† S̄†`, these layers generate the logical Clifford group (on
any number of blocks, modulo phases), and `T̄†` completes a universal set. Both single-block layers
have `d_part = 3` and bitwise CNOT has `d_part = 7`, so every generating layer corrects one
arbitrary faulty native gate. -/
theorem q37_generators :
    (PreservesCode q37 q37ParityLayer ∧
      ImplementsUpToPhase q37 (fun _ : Fin 1 => q37Xbar) q37ParityLayer (onQubit 0 tDagGate)) ∧
    ImplementsUpToPhase q37 (fun _ : Fin 1 => q37Xbar) (q37ParityLayer * q37ParityLayer)
      (onQubit 0 sDagGate) ∧
    (PreservesCode q37 q37LineLayer ∧
      ImplementsUpToPhase q37 (fun _ : Fin 1 => q37Xbar) q37LineLayer (onQubit 0 sqrtXDagGate)) ∧
    (PreservesCode (q37.prod q37) bitwiseCNOT ∧
      ImplementsUpToPhase (q37.prod q37) ![inlVec q37Xbar, inrVec q37Xbar] bitwiseCNOT
        (cnotGate 0 1)) ∧
    (∃ c : ℂ, ‖c‖ = 1 ∧ hadGate = c • (sDagGate * sqrtXDagGate * sDagGate)) ∧
    (∀ N : ℕ, 1 ≤ N →
      GeneratesCliffordModPhase (q37CliffordGens N) ∧
        IsUniversal (q37CliffordGens N ∪ q37TGens N)) ∧
    (∀ i, (f37 i).card = 3 ∨ (f37 i).card = 2) ∧
    (univ.filter fun i => (f37 i).card = 3).card = 7 ∧
    (∀ j, (lineTriple j).card = 3) ∧ (∀ j j', j ≠ j' → Disjoint (lineTriple j) (lineTriple j')) ∧
    (∀ j, (lineTriple j).image f37Part = lineSeed j ∧ IsRMLine (lineSeed j) ∧
      lineSeed j ⊆ fanoPlane) ∧ Function.Injective lineSeed ∧
    q37.partDist f37Part = 3 ∧ q37.partDist linePart = 3 ∧
    (q37.prod q37).partDist blockPairPart = 7 ∧
    KLCorrectable q37 (errorsOnParts f37Part 1) ∧ KLCorrectable q37 (errorsOnParts linePart 1) ∧
    KLCorrectable (q37.prod q37) (errorsOnParts blockPairPart 1) := by sorry

end DepthOneCSS
