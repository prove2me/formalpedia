-- Prove2me | Theorems.hex_c2.hex_7d.Thm_LatticeLindbladSim_lemma_D_3
-- name    : LatticeLindbladSim.lemma_D_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:35.152422+00:00
-- url     : https://prove2.me/theorems/c27d3cb1-2e53-596f-b5c3-f268aef2f693
-- title:
--   Lemma D.3 — O(1)-normalized block-encoding of the interleaved non-Hermitian evolution F with poly(q, t, α_H, α_D, log 1/ε) calls
-- statement:
--   There are constants $\beta_0,C>0$ and $k$ such that for all $n,q$, ancilla counts, $t\ge0$, $\delta>0$, $0<\varepsilon<1$, $\alpha_H,\alpha_D>0$ there are $0<\beta\le\beta_0$ and an oracle circuit with at most $C(2+q+t+\alpha_H+\alpha_D+\log(2/\varepsilon))^k$ calls to the block-encodings of $H$, $D$, $R_1,\dots,R_q$ and at most as many other one- and two-qubit gates such that, for all Hermitian $H$, $D\succeq0$ and $R_1,\dots,R_q$ on $n$ qubits given by an $(\alpha_H,0)$-, an $(\alpha_D,0)$- and $(1,0)$-block-encodings, the circuit is a $(\beta,\varepsilon)$-block-encoding of $F=\sum_{s_0,\dots,s_q}|s_0\dots s_q\rangle\langle s_0\dots s_q|\otimes e^{Qs_q}R_qe^{Qs_{q-1}}\cdots R_1e^{Qs_0}$ (Eq. (203)), $Q=-(iH+D)$, $s_i=k_i\delta$ with $k_i\in[0:\lfloor t/\delta\rfloor]$ stored in binary in $q+1$ registers of $\lceil\log_2(\lfloor t/\delta\rfloor+1)\rceil$ qubits, on the valid register values: $\|(\beta\langle0|_aU|0\rangle_a-F)P\|\le\varepsilon$.
--
--   Differences from the source:
--   - reading: O(·), poly(·), polylog(·) in Lemma D.3 → ∃ constants C > 0 and k ∈ ℕ (universal), chosen before every other parameter, with cost ≤ C·(2 + Σ arguments)^k; log(1/x) read as log(2/x), log T as log(2T); reason: the standard meaning of a uniform asymptotic bound; the additive constants keep the bound meaningful at the boundary of the parameter range
--   - reading: the time registers |s_0, …, s_q⟩ with s_i = kδ, k ∈ ℤ≥0, s_i ≤ t → q + 1 binary registers of ⌈log₂(⌊t/δ⌋+1)⌉ qubits holding k_i; the block-encoding condition is required on the valid values k_i ≤ ⌊t/δ⌋ (projector P on the right), F vanishing on invalid values; reason: register values beyond ⌊t/δ⌋ are padding; the paper leaves them unconstrained
--   - reading: calls to the block encodings and 'the same order of continuous single and two-qubit gates' → oracle circuit (QCirc) with oracles U_H, U_D, U_{R_i} (each call to U, U† or controlled-U counts once), structure independent of the oracles; other gates arbitrary one- and two-qubit unitaries; reason: the standard query model
--   - reading: β ≤ O(1) → ∃ β with 0 < β ≤ β₀, β₀ universal; reason: uniform O-convention
-- source:
--   arXiv:2609.36203v1, Lemma D.3, p. 43

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_1b.hex_67.Def_LatticeLindbladSim_Circuits

set_option autoImplicit false

open Matrix
open scoped Matrix ComplexOrder

namespace LatticeLindbladSim

attribute [local instance] Classical.propDecidable

/-- **Lemma D.3** (arXiv:2609.36203v1, p. 43), non-Hermitian evolution with interleaved jumps.
There are constants `β₀`, `C`, `k` such that for all `n`, `q`, ancilla counts, `t ≥ 0`, `δ > 0`,
`0 < ε < 1`, `α_H, α_D > 0` there is an oracle circuit with at most
`C(2 + q + t + α_H + α_D + log(2/ε))^k` calls to the block-encodings of `H`, `D`, `R_1, …, R_q` and at most
as many other one- and two-qubit gates, and some `0 < β ≤ β₀`, such that for all Hermitian `H`, all
`D ⪰ 0` on `n` qubits and all `R_1, …, R_q`, given an `(α_H, 0)`-block-encoding of `H`, an
`(α_D, 0)`-block-encoding of `D` and `(1, 0)`-block-encodings of the `R_i`, the circuit is a
`(β, ε)`-block-encoding of
`F = ∑_{s_0, …, s_q} |s_0 … s_q⟩⟨s_0 … s_q| ⊗ e^{Q s_q} R_q e^{Q s_{q−1}} ⋯ R_1 e^{Q s_0}` (Eq. (203)),
`Q = −(iH + D)`, `s_i = k_i δ`, `k_i ∈ [0 : ⌊t/δ⌋]` stored in binary in `q + 1` registers of
`⌈log₂(⌊t/δ⌋ + 1)⌉` qubits: `‖(β ⟨0|_a U |0⟩_a − F) P‖ ≤ ε` with `P` the projector onto the valid register
values (`F` vanishes on invalid values). -/
theorem lemma_D_3 :
    ∃ β₀ C : ℝ, 0 < β₀ ∧ 0 < C ∧ ∃ k : ℕ,
      ∀ (n q nH nD : ℕ) (nR : Fin q → ℕ) (t δ ε αH αD : ℝ),
        0 ≤ t → 0 < δ → 0 < ε → ε < 1 → 0 < αH → 0 < αD →
        let w := Nat.clog 2 (⌊t / δ⌋₊ + 1)
        let anc : Fin 2 ⊕ Fin q → ℕ := Sum.elim ![nH, nD] nR
        ∃ (β : ℝ) (na : ℕ) (c : QCirc ((Fin n ⊕ (Fin (q + 1) × Fin w)) ⊕ Fin na)
            (withAnc (fun _ : Fin n ⊕ (Fin (q + 1) × Fin w) => 2) na)
            (Fin 2 ⊕ Fin q) (fun o => (Fin n → Fin 2) × (Fin (anc o) → Fin 2))),
          0 < β ∧ β ≤ β₀ ∧
          (c.callCount : ℝ) ≤ C * (2 + q + t + αH + αD + Real.log (2 / ε)) ^ k ∧
          (c.gateCount : ℝ) ≤ C * (2 + q + t + αH + αD + Real.log (2 / ε)) ^ k ∧
          ∀ (H Dm : Op (Fin n → Fin 2)) (R : Fin q → Op (Fin n → Fin 2))
            (orc : (o : Fin 2 ⊕ Fin q) → Op ((Fin n → Fin 2) × (Fin (anc o) → Fin 2))),
            H.IsHermitian → Dm.PosSemidef →
            (∀ o, orc o ∈ Matrix.unitaryGroup _ ℂ) →
            (∀ x y, (αH : ℂ) * orc (.inl 0) (x, 0) (y, 0) = H x y) →
            (∀ x y, (αD : ℂ) * orc (.inl 1) (x, 0) (y, 0) = Dm x y) →
            (∀ i x y, orc (.inr i) (x, 0) (y, 0) = R i x y) →
            let Q : Op (Fin n → Fin 2) := -(Complex.I • H + Dm)
            let kval (c : RCfg (fun _ : Fin n ⊕ (Fin (q + 1) × Fin w) => 2)) (i : Fin (q + 1)) : ℕ :=
              ∑ b : Fin w, (c (.inr (i, b))).val * 2 ^ b.val
            let valid (c : RCfg (fun _ : Fin n ⊕ (Fin (q + 1) × Fin w) => 2)) : Prop :=
              ∀ i, kval c i ≤ ⌊t / δ⌋₊
            let prodOp (kk : Fin (q + 1) → ℕ) : Op (Fin n → Fin 2) :=
              ((List.ofFn fun i : Fin q =>
                  NormedSpace.exp ((((kk i.succ : ℝ) * δ : ℝ) : ℂ) • Q) * R i).reverse.prod) *
                NormedSpace.exp ((((kk 0 : ℝ) * δ : ℝ) : ℂ) • Q)
            let Fop : Op (RCfg (fun _ : Fin n ⊕ (Fin (q + 1) × Fin w) => 2)) := fun x y =>
              if (∀ p, x (.inr p) = y (.inr p)) ∧ valid x then
                prodOp (kval x) (fun i => x (.inl i)) (fun i => y (.inl i))
              else 0
            let P : Op (RCfg (fun _ : Fin n ⊕ (Fin (q + 1) × Fin w) => 2)) :=
              Matrix.diagonal fun x => if valid x then 1 else 0
            opNorm (((β : ℂ) • blockOf (c.unitary orc) - Fop) * P) ≤ ε := by sorry

end LatticeLindbladSim
