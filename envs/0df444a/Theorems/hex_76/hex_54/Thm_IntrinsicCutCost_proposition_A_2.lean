-- Prove2me | Theorems.hex_76.hex_54.Thm_IntrinsicCutCost_proposition_A_2
-- name    : IntrinsicCutCost.proposition_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:20.621665+00:00
-- url     : https://prove2.me/theorems/765452a3-4900-5bae-a956-42e319633bf1
-- title:
--   Proposition A.2: sectorwise instrument rigidity with recorded Pauli frames
-- statement:
--   Let $\{\Pi_s\}$ be the syndrome projectors of a stabilizer code with independent commuting signed generators (mutually orthogonal, nonzero, summing to $I$). Let $\{\mathcal E_o\}$ be a finite trace-preserving instrument on the data with a Kraus refinement $\mathcal E_o(\rho)=\sum_\alpha K_{o,\alpha}\rho K_{o,\alpha}^\dagger$, reported syndrome $s(o)$, and physical Pauli frame $P_o=e^{i\theta_o}P(v_o)$ specified by the observed record $o$. Assume that for every syndrome $t$ and every unit vector $|\psi\rangle\in\operatorname{ran}\Pi_t$
--
--   $$
--   \sum_{o:s(o)\ne t}\operatorname{Tr}\mathcal E_o(|\psi\rangle\langle\psi|)=0,\qquad\sum_{o:s(o)=t}P_o^\dagger\mathcal E_o(|\psi\rangle\langle\psi|)P_o=|\psi\rangle\langle\psi|.
--   $$
--
--   Then
--
--   1. there are scalars $c_{o,\alpha}$ with $K_{o,\alpha}=c_{o,\alpha}P_o\Pi_{s(o)}$ and $\sum_{o:s(o)=s}\sum_\alpha|c_{o,\alpha}|^2=1$ for every $s$;
--   2. $\sum_{o:s(o)=s}P_o^\dagger\mathcal E_o(X)P_o=\Pi_sX\Pi_s$ for every data operator $X$;
--   3. the same identity holds after tensoring with the identity on any reference system;
--   4. a hardware circuit with the resources of Definition 2.2 that is exact up to a Pauli frame recorded at the end of each observed branch obeys Theorem 3.5 ($\chi_{Q\cap L}\le2g_L(\beta)$, $\operatorname{depth}\ge\kappa/2$, no exact circuit across an empty boundary with positive cost) and the primitive-dependent refinements of Remark 3.6 (rank-two crossing count and CNOT layer bound, the mixed bound (3.11), the matching bound).
--
--   Sectorwise exactness on pure states therefore already forces the full instrument identity, and tracking Pauli frames classically does not weaken any crossing lower bound.
--
--   Differences from the source:
--   - reading: the circuit obeys Theorem 3.5 and the primitive-dependent refinements of Remark 3.6 → the clauses of Theorem 3.5 and the rank-two, CNOT-layer, mixed (3.11) and matching clauses of Remark 3.6 for framed-exact circuits; reason: these are the refinements of Remark 3.6 that concern a given circuit; the sharpness example is not a property of a circuit
--   - encoding: a physical Pauli operator P_o → e^{iθ_o} P(v_o) with P(v_o) the Hermitian Pauli of a binary vector; reason: every Pauli operator has this form
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Proposition A.2, eqs. (A.21)-(A.25), pp. 37-38; Remark 2.5, p. 13

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit

namespace IntrinsicCutCost

open Matrix
open scoped Kronecker

/-- Proposition A.2 (arXiv:2609.39705v2, pp. 37-38, eqs. (A.21)-(A.25)): sectorwise instrument
rigidity with recorded Pauli frames.  Let `{E_o}` be a finite trace-preserving instrument on the
data with Kraus refinement `K_{o,α}`, reported syndrome `s(o)` and physical Pauli frame
`P_o = e^{iθ_o} P(v_o)` chosen by the observed record.  If for every syndrome `t` and every unit
vector `ψ ∈ ran Π_t` the wrong-sector probability vanishes and
`∑_{o : s(o)=t} P_o† E_o(|ψ⟩⟨ψ|) P_o = |ψ⟩⟨ψ|`, then `K_{o,α} = c_{o,α} P_o Π_{s(o)}` with
`∑_{o : s(o)=s} ∑_α |c_{o,α}|² = 1`, the framed Lüders identity
`∑_{o : s(o)=s} P_o† E_o(X) P_o = Π_s X Π_s` holds on every operator and after tensoring with any
reference; and a hardware circuit of Definition 2.2 that is exact up to a recorded Pauli frame
obeys Theorem 3.5 and the refinements of Remark 3.6. -/
theorem proposition_A_2 {D : Type} [Fintype D] [DecidableEq D]
    (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) :
    (∀ (O : Type) [Fintype O] [DecidableEq O] (m : ℕ)
      (K : O → Fin m → Matrix (D → Fin 2) (D → Fin 2) ℂ) (s : O → Fin C.r → ZMod 2)
      (v : O → BinVec D) (θ : O → ℝ),
      let P : O → Matrix (D → Fin 2) (D → Fin 2) ℂ :=
        fun o => Complex.exp ((θ o : ℂ) * Complex.I) • pauliOp (v o)
      ∑ o, ∑ α, (K o α)ᴴ * K o α = 1 →
      (∀ (t : Fin C.r → ZMod 2) (ψ : (D → Fin 2) → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
          C.proj t *ᵥ ψ = ψ →
          ∑ o ∈ Finset.univ.filter (fun o => s o ≠ t), ∑ α, ∑ x, ‖(K o α *ᵥ ψ) x‖ ^ 2 = 0) →
      (∀ (t : Fin C.r → ZMod 2) (ψ : (D → Fin 2) → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
          C.proj t *ᵥ ψ = ψ →
          ∑ o ∈ Finset.univ.filter (fun o => s o = t), ∑ α,
            (P o)ᴴ * Matrix.vecMulVec (K o α *ᵥ ψ) (star (K o α *ᵥ ψ)) * P o =
            Matrix.vecMulVec ψ (star ψ)) →
      (∃ c : O → Fin m → ℂ, (∀ o α, K o α = c o α • (P o * C.proj (s o))) ∧
          ∀ t, ∑ o ∈ Finset.univ.filter (fun o => s o = t), ∑ α, ‖c o α‖ ^ 2 = 1) ∧
      (∀ (t : Fin C.r → ZMod 2) (X : Matrix (D → Fin 2) (D → Fin 2) ℂ),
          ∑ o ∈ Finset.univ.filter (fun o => s o = t), ∑ α,
            (P o)ᴴ * (K o α * X * (K o α)ᴴ) * P o = C.proj t * X * C.proj t) ∧
      ∀ (Rf : Type) [Fintype Rf] [DecidableEq Rf] (t : Fin C.r → ZMod 2)
        (X : Matrix ((D → Fin 2) × Rf) ((D → Fin 2) × Rf) ℂ),
        ∑ o ∈ Finset.univ.filter (fun o => s o = t), ∑ α,
          ((P o) ⊗ₖ (1 : Matrix Rf Rf ℂ))ᴴ * ((K o α) ⊗ₖ (1 : Matrix Rf Rf ℂ)) * X *
            ((K o α) ⊗ₖ (1 : Matrix Rf Rf ℂ))ᴴ * ((P o) ⊗ₖ (1 : Matrix Rf Rf ℂ)) =
          (C.proj t ⊗ₖ (1 : Matrix Rf Rf ℂ)) * X * (C.proj t ⊗ₖ (1 : Matrix Rf Rf ℂ))) ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (pos : D ↪ V)
      (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D)), c.IsFramedExact C →
      (∀ (L : Finset V) (β : c.FTraj), c.K β ≠ 0 →
          chi C.space (dataIn pos L : Set D) ≤ 2 * c.cross L β) ∧
      kappa G pos C.space / 2 ≤ (c.depth : ℝ) ∧
      (∀ L : Finset V, edgeBoundary G L = ∅ → chi C.space (dataIn pos L : Set D) = 0) ∧
      (∀ L : Finset V, c.AllPrims (fun p => p.Crosses L → p.IsRankTwo) →
          ∀ β, c.K β ≠ 0 → chi C.space (dataIn pos L : Set D) ≤ c.cross L β) ∧
      (∀ L : Finset V, c.AllPrims (fun p => p.Crosses L → p.IsCNOT) →
          0 < (edgeBoundary G L).card →
          (chi C.space (dataIn pos L : Set D) : ℝ) / (edgeBoundary G L).card ≤
            c.worstLayersWith QOp.IsCNOT) ∧
      (∀ L : Finset V, c.AllPrims (fun p => p.Crosses L → p.IsUnitary ∨ p.IsPauliMeas) →
          ∀ β, c.K β ≠ 0 → chi C.space (dataIn pos L : Set D) ≤
            2 * c.crossWith L (fun p => p.IsUnitary ∧ ¬ p.IsPauliMeas) β +
              c.crossWith L QOp.IsPauliMeas β) ∧
      (∀ L : Finset V, 0 < bdryMatching G L →
          (chi C.space (dataIn pos L : Set D) : ℝ) / (2 * bdryMatching G L) ≤ c.depth) := by sorry

end IntrinsicCutCost
