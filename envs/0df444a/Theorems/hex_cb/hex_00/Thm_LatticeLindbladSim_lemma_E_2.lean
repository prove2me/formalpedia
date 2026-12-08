-- Prove2me | Theorems.hex_cb.hex_00.Thm_LatticeLindbladSim_lemma_E_2
-- name    : LatticeLindbladSim.lemma_E_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:35.463107+00:00
-- url     : https://prove2.me/theorems/cb00e579-2180-5590-96ae-7f58ed7bbe5f
-- title:
--   Lemma E.2 — controlled amplitude preparation with O(2^{p+2r}) gates
-- statement:
--   There is a constant $C>0$ such that for all $p,r$ and all $p_c(b)\ge0$ ($b\in\{0,1\}^p$, $c$ ranging over the $2^r$ basis states of $r$ qubits) with $\sum_cp_c(b)\le1$, some circuit of at most $C2^{p+2r}$ arbitrary one- and two-qubit gates on $p+r+n_a$ qubits has a unitary with $U|b\rangle|0\rangle|0\rangle_a=\sum_c\sqrt{p_c(b)}|b\rangle|c\rangle|0\rangle_a+|\perp_b\rangle$, $(I\otimes I\otimes|0\rangle_a\langle0|)|\perp_b\rangle=0$, for every $b$.
--
--   Differences from the source:
--   - reading: (I⊗I⊗|0⟩_a⟨0|)|⊥_b⟩ ∈ (ℂ²)^{⊗r} → (I⊗I⊗|0⟩_a⟨0|)|⊥_b⟩ = 0, stated as the amplitudes of U|b,0,0⟩ on ancilla value 0; reason: notation repair: the garbage is flagged by the ancilla, as in the proof (|1⟩_3 flag) and in Lemma E.1
--   - encoding: c ∈ [0 : 2^r − 1] → r-bit strings c : Fin r → Fin 2; reason: binary encoding of the index
--   - reading: O(·), poly(·), polylog(·) in Lemma E.2 → ∃ constants C > 0 and k ∈ ℕ (universal), chosen before every other parameter, with cost ≤ C·(2 + Σ arguments)^k; log(1/x) read as log(2/x), log T as log(2T); reason: the standard meaning of a uniform asymptotic bound; the additive constants keep the bound meaningful at the boundary of the parameter range
-- source:
--   arXiv:2609.36203v1, Lemma E.2, p. 46

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_1b.hex_67.Def_LatticeLindbladSim_Circuits

set_option autoImplicit false

namespace LatticeLindbladSim

attribute [local instance] Classical.propDecidable

/-- **Lemma E.2** (arXiv:2609.36203v1, p. 46). There is a constant `C` such that for all `p, r` and
all `p_c(b) ≥ 0` (`b ∈ {0,1}^p`, `c` ranging over the `2^r` basis states of `r` qubits) with
`∑_c p_c(b) ≤ 1`, some unitary on `p + r + n_a` qubits built from at most `C·2^{p+2r}` arbitrary one- and
two-qubit gates satisfies `U|b⟩|0⟩|0⟩_a = ∑_c √p_c(b) |b⟩|c⟩|0⟩_a + |⊥_b⟩` with
`(I ⊗ I ⊗ |0⟩_a⟨0|)|⊥_b⟩ = 0`, for every `b`. -/
theorem lemma_E_2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p r : ℕ) (pc : (Fin p → Fin 2) → (Fin r → Fin 2) → ℝ),
        (∀ b c, 0 ≤ pc b c) → (∀ b, ∑ c, pc b c ≤ 1) →
        ∃ (na : ℕ) (circ : GCirc (Fin p ⊕ (Fin r ⊕ Fin na)) (fun _ => 2)),
          (circ.gateCount : ℝ) ≤ C * 2 ^ (p + 2 * r) ∧
          ∀ (b : Fin p → Fin 2) (y : RCfg (fun _ : Fin p ⊕ (Fin r ⊕ Fin na) => 2)),
            (∀ i, y (.inr (.inr i)) = 0) →
            circ.unitary y (fun q => match q with
              | .inl i => b i
              | .inr _ => 0) =
              if ∀ i, y (.inl i) = b i then
                ((Real.sqrt (pc b fun i => y (.inr (.inl i))) : ℝ) : ℂ)
              else 0 := by sorry

end LatticeLindbladSim
