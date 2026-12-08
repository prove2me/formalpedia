-- Prove2me | Theorems.hex_63.hex_30.Thm_LatticeLindbladSim_lemma_F_1
-- name    : LatticeLindbladSim.lemma_F_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:36.192802+00:00
-- url     : https://prove2.me/theorems/6330fd23-732b-56f0-b1a5-be953e5b3880
-- title:
--   Lemma F.1 — unitary approximating a near-isometric block-encoded compression to ε₀ + O(ε) with O(α log 1/ε) calls
-- statement:
--   There is a universal constant $C>0$ such that for every finite dimension of $H$, every number $n_A$ of block-encoding ancillas, $\alpha>0$ and $0<\varepsilon<1$ there is an oracle circuit on $H\otimes H_A$ ($H_A$ a register of ancilla qubits) with at most $C(1+\alpha)\log(2/\varepsilon)$ calls to $U_A$, $R_{in}$, $R_{out}$ and at most as many other one- and two-qubit gates such that for every operator $A$ on $H$, orthogonal projectors $\Pi_{in},\Pi_{out}$ and $0\le\varepsilon_0<1$ with $\|\Pi_{in}A^\dagger\Pi_{out}A\Pi_{in}-\Pi_{in}\|\le\varepsilon_0$, and every $(\alpha,\varepsilon)$-block-encoding $U_A$ of $A$, given $R_{in}=I-2\Pi_{in}$, $R_{out}=I-2\Pi_{out}$, its unitary $U$ satisfies $\|\Pi_{out}(\langle0|_{H_A}U|0\rangle_{H_A}-A)\Pi_{in}\|\le\varepsilon_0+C\varepsilon$.
--
--   Differences from the source:
--   - reading: O(·), poly(·), polylog(·) in Lemma F.1 → ∃ constants C > 0 and k ∈ ℕ (universal, independent of ε₀, α and dim H), chosen before every other parameter, with cost ≤ C·(2 + Σ arguments)^k; log(1/x) read as log(2/x), log T as log(2T); reason: the standard meaning of a uniform asymptotic bound; the additive constants keep the bound meaningful at the boundary of the parameter range
--   - reading: 'implemented with O(α log(1/ε)) calls to U_A, R_in, R_out' → an oracle circuit (QCirc) whose structure depends only on dim H, n_A, α, ε; the oracles U_A, R_in, R_out enter only through calls (inverses and controlled versions count once); reason: the standard query model
--   - reading: H a Hilbert space → H finite-dimensional (one register of dimension D_H); reason: every use in the paper is finite-dimensional
-- source:
--   arXiv:2609.36203v1, Lemma F.1, p. 50

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_1b.hex_67.Def_LatticeLindbladSim_Circuits

set_option autoImplicit false

open Matrix
open scoped Matrix

namespace LatticeLindbladSim

attribute [local instance] Classical.propDecidable

/-- **Lemma F.1** (arXiv:2609.36203v1, p. 50). There is a universal constant `C > 0` such that for
every finite dimension `D_H` of `H`, every number `n_A` of block-encoding ancillas, `α > 0` and
`0 < ε < 1` there is an oracle circuit on `H ⊗ (ℂ²)^{⊗n_a}` with at most `C(1 + α) log(2/ε)` calls to
`U_A`, `R_in`, `R_out` (inverses and controlled versions included) and at most `C(1 + α) log(2/ε)`
other one- and two-qubit gates such that: for every operator `A` on `H`, orthogonal projectors
`Π_in`, `Π_out` and `0 ≤ ε₀ < 1` with `‖Π_in A† Π_out A Π_in − Π_in‖ ≤ ε₀`, and every `(α, ε)`-block-encoding
`U_A` of `A`, given `R_in = I − 2Π_in` and `R_out = I − 2Π_out`, the unitary `U` of the circuit satisfies
`‖Π_out (⟨0|_{H_A} U |0⟩_{H_A} − A) Π_in‖ ≤ ε₀ + C ε`. Oracles: `none` is `U_A` (on `H` and `n_A`
qubits), `some true` is `R_in`, `some false` is `R_out` (on `H`). -/
theorem lemma_F_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (DH nA : ℕ) (α ε : ℝ), 0 < α → 0 < ε → ε < 1 →
        ∃ (na : ℕ) (c : QCirc (Unit ⊕ Fin na) (withAnc (fun _ : Unit => DH) na) (Option Bool)
            (fun o => Fin DH × (Fin (o.elim nA fun _ => 0) → Fin 2))),
          (c.callCount : ℝ) ≤ C * (1 + α) * Real.log (2 / ε) ∧
          (c.gateCount : ℝ) ≤ C * (1 + α) * Real.log (2 / ε) ∧
          ∀ (A Pin Pout : Op (Fin DH)) (ε₀ : ℝ) (UA : Op (Fin DH × (Fin nA → Fin 2))),
            Pin.IsHermitian → Pin * Pin = Pin → Pout.IsHermitian → Pout * Pout = Pout →
            0 ≤ ε₀ → ε₀ < 1 → opNorm (Pin * Aᴴ * Pout * A * Pin - Pin) ≤ ε₀ →
            UA ∈ Matrix.unitaryGroup _ ℂ →
            opNorm ((α : ℂ) • Matrix.of (fun x y => UA (x, 0) (y, 0)) - A) ≤ ε →
            let orc : (o : Option Bool) → Op (Fin DH × (Fin (o.elim nA fun _ => 0) → Fin 2)) :=
              fun o => match o with
                | none => UA
                | some true => fun x y => (1 - (2 : ℂ) • Pin) x.1 y.1
                | some false => fun x y => (1 - (2 : ℂ) • Pout) x.1 y.1
            let B : Op (Fin DH) := Matrix.of fun i j => blockOf (c.unitary orc) (fun _ => i) (fun _ => j)
            opNorm (Pout * (B - A) * Pin) ≤ ε₀ + C * ε := by sorry

end LatticeLindbladSim
