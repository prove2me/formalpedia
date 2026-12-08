-- Prove2me | Theorems.hex_b4.hex_85.Thm_PDPCPolar_degradable_capacity_achievable
-- name    : PDPCPolar.degradable_capacity_achievable
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:11.167238+00:00
-- url     : https://prove2.me/theorems/b48561da-4c52-591e-b34c-2cf1eb196c48
-- title:
--   Degradable PDPC channels: Theorem 2 with a diagonal maximizer achieves the quantum capacity
-- statement:
--   Let $d$ be prime and $N$ a degradable PDPC channel. Then there is a probability vector $p$ such that
--   1. $|\chi_p\rangle=\sum_k\sqrt{p_k}|k\rangle|k\rangle$ maximizes $-H(A|B)_\sigma$, $\sigma=N_B[\chi_{AB}]$, over all pure inputs $|\chi\rangle_{AB}$ ($A\cong\mathbb C^d$);
--   2. the sets of coherent informations of $N^{\otimes n}$ are bounded above, and the quantum capacity, the regularized coherent information $\lim_nQ^1(N^{\otimes n})/n$, equals this maximum;
--   3. the maximum equals $-H(A|B)_\sigma$ for $\sigma_{AB}=N_B[\chi_{p,AB}]$;
--   4. for every $0<\beta<\frac12$, Theorem 2 with this $p$ has net rate converging to the maximum as $m=2^n\to\infty$; successive-cancellation decoders exist for every $m$; and for every choice of them the output fidelity with the maximally entangled state tends to $1$.
--
--   Differences from the source:
--   - reading: "its quantum capacity is the maximum of −H(A|B)_σ over input states" → lim_n Q¹(N^{⊗n})/n = the maximum (clause 2); reason: the quantum capacity is read as the regularized coherent information (Lloyd–Shor–Devetak), the convention of the platform; for degradable channels it equals the single-letter maximum
--   - reading: "the maximum is attained by an input |χ⟩ = Σ_k √p_k |k⟩|k⟩" → there exists p such that χ_p is a maximizer; reason: uniqueness is not claimed
--   - reading: "Theorem 2 with this p_k then achieves the quantum capacity" → net rate → the maximum and fidelity → 1 for every choice of SC decoders, which exist; reason: achievability by the paper's scheme, as in the pure-loss argument
--   - encoding: Q¹(N^{⊗n}) as a maximum → sSup of the coherent informations over unit inputs, with BddAbove asserted as a conclusion; reason: rules out the real sSup junk value on an unbounded set; the set is nonempty and the maximum is attained by compactness
--   - encoding: input states with any reference system → pure inputs with reference of the input dimension (d, resp. d^n); reason: every input state has such a purification and the coherent information depends only on the input state
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Degradable PDPC capacity achievability (Sec. 4.8, p. 14), p. 14

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC
import Definitions.hex_b5.hex_f9.Def_PDPCPolar_EACSS
import Definitions.hex_97.hex_c2.Def_PDPCPolar_LOCC
import Definitions.hex_70.hex_76.Def_PDPCPolar_Polar

open Matrix Filter Topology
open scoped ComplexOrder

namespace PDPCPolar

/-- arXiv:2610.03674v1, Sec. 4.8, p. 14: Theorem 2 achieves the quantum capacity of every degradable
PDPC channel. Let `N` be a degradable PDPC channel. Then there is a probability vector `p` such that
`|χ⟩ = ∑_k √p_k |k⟩|k⟩` maximizes `−H(A|B)_σ` over all pure inputs; this maximum is the quantum
capacity, read as the regularized coherent information `lim_n Q¹(N^{⊗n})/n`; it equals
`−H(A|B)_σ` for `σ_AB = N_B[χ_AB]`; and for every `0 < β < 1/2` the Theorem 2 codes with this `p` have
net rate converging to it and, with successive-cancellation decoders (which exist), output fidelity
tending to `1` as `m = 2^n → ∞`. -/
theorem degradable_capacity_achievable (d : ℕ) [Fact d.Prime] (α : ZMod d → ZMod d → ℂ)
    (hα : IsPDPC α) (hdeg : IsDegradable α) :
    ∃ p : ZMod d → ℝ, IsProbVec p ∧
      (∀ χ : ZMod d × ZMod d → ℂ, IsUnitVec χ → cohInfo α χ ≤ cohInfo α (chiP p)) ∧
      (∀ n, BddAbove (Q1Set α n)) ∧
      Tendsto (fun n : ℕ => Q1 α n / n) atTop (𝓝 (cohInfo α (chiP p))) ∧
      cohInfo α (chiP p) = negCondEnt (sigmaAB α p) ∧
      ∀ β : ℝ, 0 < β → β < 1 / 2 →
        Tendsto (fun n : ℕ => polarRate n α p β) atTop (𝓝 (cohInfo α (chiP p))) ∧
        (∃ (dec : (n : ℕ) → AmpDecRule n α p β) (Pm : (n : ℕ) → PhaseMeasFamily d n),
          ∀ n, IsSCAmp n α p β (dec n) ∧ IsOptPhaseProj n α p β (Pm n)) ∧
        ∀ (dec : (n : ℕ) → AmpDecRule n α p β) (Pm : (n : ℕ) → PhaseMeasFamily d n),
          (∀ n, IsSCAmp n α p β (dec n)) → (∀ n, IsOptPhaseProj n α p β (Pm n)) →
          Tendsto (fun n : ℕ => scFid n α p β (dec n) (Pm n)) atTop (𝓝 1) := by sorry

end PDPCPolar
