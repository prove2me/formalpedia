-- Prove2me | Theorems.hex_a8.hex_ba.Thm_LatticeLindbladSim_lemma_3_21
-- name    : LatticeLindbladSim.lemma_3_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:23.487807+00:00
-- url     : https://prove2.me/theorems/a8ba517f-c8f9-53b5-8aca-51cc7ea33796
-- title:
--   Lemma 3.21 — O(1)-normalized block-encoding of W̃ with poly(n_c, K, T₀δ, log 1/ε, log 1/δ) gates and ancillas
-- statement:
--   Fix $d$, the locality $\kappa$ and the number of groups $p$. There are constants $\beta_0,C>0$ and $k$ such that in the setting of Section 3.5.2 ($\kappa$-local $h_j$, $L_j$), for every cutoff $n_c\ge1$ (p. 18) and every $0<\varepsilon<1$, some circuit of at most $C(2+n_c+K+T_0\delta+\log(2/\varepsilon)+\log(2/\delta))^k$ arbitrary one- and two-register gates on the $n$ system qudits, the registers $ex(b)$, $ex(a)$ (Definition 3.14) and at most as many ancilla qubits is a $(\beta,\varepsilon)$-block-encoding of $\tilde W$ (Lemma 3.19) with $0<\beta\le\beta_0$ on the valid encodings: $\|(\beta\langle0|_aU|0\rangle_a-\tilde W)P\|\le\varepsilon$, $P$ the projector onto $|ex(b),ex(a)\rangle$, $a,b\in B^{\le n_c}$.
--
--   Differences from the source:
--   - reading: O(·), poly(·), polylog(·) in Lemma 3.21 → ∃ constants C > 0 and k ∈ ℕ (depending only on d, the locality κ and p), chosen before every other parameter, with cost ≤ C·(2 + Σ arguments)^k; log(1/x) read as log(2/x), log T as log(2T); reason: the standard meaning of a uniform asymptotic bound; the additive constants keep the bound meaningful at the boundary of the parameter range
--   - reading: a (β,ε)-block encoding of W̃ (an operator on the excitation registers ⊗ system) → the condition on the span of valid encodings |ex(b), ex(a)⟩ (projector P on the right); W̃ transported to the bit registers of Definition 3.14; reason: W̃ is only defined on valid encodings; the circuit's action on other bit strings is unconstrained
--   - reading: 'gates' (Section 3.5) → arbitrary unitaries on one register or on two distinct registers (qudits or qubits), no locality constraint; reason: Section 3.5 and the appendices count gates without locality; locality is restored in the proof of Theorem 2.1
-- source:
--   arXiv:2609.36203v1, Lemma 3.21, p. 23

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation
import Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision
import Definitions.hex_0b.hex_81.Def_LatticeLindbladSim_Compressed
import Definitions.hex_1b.hex_67.Def_LatticeLindbladSim_Circuits

set_option autoImplicit false

open Matrix
open scoped Matrix

namespace LatticeLindbladSim

attribute [local instance] Classical.propDecidable

/-- **Lemma 3.21** (arXiv:2609.36203v1, p. 23), block encoding of `W̃`. Fix the local dimension
`d`, the locality `κ` and the number of groups `p`. There are constants `β₀`, `C`, `k` such that in the
setting of Section 3.5.2, for every cutoff `n_c ≥ 1` (p. 18) and every `0 < ε < 1`, some circuit of at most
`C(2 + n_c + K + T₀δ + log(2/ε) + log(2/δ))^k` arbitrary one- and two-register gates on the `n` system
qudits, the two excitation-location registers `ex(b)`, `ex(a)` (Definition 3.14) and at most as many
ancilla qubits is a `(β, ε)`-block-encoding of `W̃` (Lemma 3.19) with `0 < β ≤ β₀`:
`‖(β ⟨0|_a U |0⟩_a − W̃) P‖ ≤ ε`, `P` the projector onto valid encodings `|ex(b), ex(a)⟩`, `a, b ∈ B^{≤n_c}`. -/
theorem lemma_3_21 (d κ p : ℕ) :
    ∃ β₀ Cc : ℝ, 0 < β₀ ∧ 0 < Cc ∧ ∃ k : ℕ,
      ∀ (n : ℕ) (C : CollSetting n d), C.Admissible → C.Local κ → C.p = p →
      ∀ (nc : ℕ) (ε : ℝ), 1 ≤ nc → 0 < ε → ε < 1 →
        let R0 := Fin n ⊕ (ExReg C nc ⊕ ExReg C nc)
        let dims0 : R0 → ℕ := Sum.elim (fun _ => d) (fun _ => 2)
        ∃ (β : ℝ) (na : ℕ) (c : GCirc (R0 ⊕ Fin na) (withAnc dims0 na)),
          0 < β ∧ β ≤ β₀ ∧
          (c.gateCount : ℝ) ≤
            Cc * (2 + nc + C.K + C.T0 * C.δ + Real.log (2 / ε) + Real.log (2 / C.δ)) ^ k ∧
          (na : ℝ) ≤
            Cc * (2 + nc + C.K + C.T0 * C.δ + Real.log (2 / ε) + Real.log (2 / C.δ)) ^ k ∧
          let sysOf (x : RCfg dims0) : Sys n d := fun i => x (.inl i)
          let isEnc (x : RCfg dims0) (a b : C.Cfg) : Prop :=
            C.InB nc a ∧ C.InB nc b ∧ (∀ q, x (.inr (.inl q)) = exEnc C nc b q) ∧
              (∀ q, x (.inr (.inr q)) = exEnc C nc a q)
          let Wt : Op (RCfg dims0) := fun x y =>
            ∑ a : C.Cfg, ∑ b : C.Cfg,
              if isEnc x a b ∧ isEnc y a b then C.Rtilde a b (sysOf x) (sysOf y) else 0
          let P : Op (RCfg dims0) :=
            Matrix.diagonal fun x => if ∃ a b, isEnc x a b then 1 else 0
          opNorm (((β : ℂ) • blockOf c.unitary - Wt) * P) ≤ ε := by sorry

end LatticeLindbladSim
