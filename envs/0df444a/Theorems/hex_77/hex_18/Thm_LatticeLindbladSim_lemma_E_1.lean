-- Prove2me | Theorems.hex_77.hex_18.Thm_LatticeLindbladSim_lemma_E_1
-- name    : LatticeLindbladSim.lemma_E_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:41.62261+00:00
-- url     : https://prove2.me/theorems/771869e0-23a4-5a7c-8b12-befa57ee81db
-- title:
--   Lemma E.1 — U_in for one group: Σ_b f_{a,b} ≤ 8 and an exact poly(log n, n_c, log 1/ν) preparation circuit
-- statement:
--   Let $n=2^m$, $n_c=2^{m_c}-1$, $\nu=2^{-r}$ with $nn_c\nu\le1$, $C^{\le n_c}=\{b\in\{0,1\}^n:|b|\le n_c\}$ and $f_{a,b}=(n\nu)^{|a\setminus b|-|b\setminus a|}\nu^{|b\setminus a|}$. Then (i) $\sum_{b\in C^{\le n_c}}f_{a,b}\le8$ for every $a\in C^{\le n_c}$, and (ii) there are constants $C,k$ such that for all such $m,m_c,r$ some circuit of at most $C(2+m+n_c+r)^k$ arbitrary one- and two-qubit gates on $2(n_cm+m_c)+n_a$ qubits, $n_a\le C(2+m+n_c+r)^k$, satisfies $U|ex(a)\rangle|0\rangle|0\rangle_a=8^{-1/2}\sum_{b\in C^{\le n_c}}\sqrt{f_{a,b}}|ex(a)\rangle|ex(b)\rangle|0\rangle_a+|\perp_a\rangle$, $(|0\rangle_a\langle0|)|\perp_a\rangle=0$, for every $a\in C^{\le n_c}$; $ex(b)$ stores the sorted positions in $n_c$ blocks of $m$ bits and the count in $m_c$ bits (Definition 3.14).
--
--   Differences from the source:
--   - reading: positions j ∈ [1:n] stored in ⌈log₂ n⌉ = m bits → 0-based positions in m little-endian bits; unused blocks 0; count in m_c bits; reason: the 1-based position n needs m+1 bits; with 0-based positions ex(b) has n_c m + m_c bits as the lemma says
--   - reading: O(·), poly(·), polylog(·) in Lemma E.1 → ∃ constants C > 0 and k ∈ ℕ (universal), chosen before every other parameter, with cost ≤ C·(2 + Σ arguments)^k; log(1/x) read as log(2/x), log T as log(2T); reason: the standard meaning of a uniform asymptotic bound; the additive constants keep the bound meaningful at the boundary of the parameter range
--   - encoding: U|ex(a)⟩|0⟩|0⟩_a = 8^{−1/2}Σ_b √f_{a,b}|ex(a)⟩|ex(b)⟩|0⟩_a + |⊥_a⟩ → the amplitudes of U|ex(a),0,0⟩ on every output with ancilla value 0; reason: same content; the action on invalid encodings is unconstrained
-- source:
--   arXiv:2609.36203v1, Lemma E.1, p. 45

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision
import Definitions.hex_0b.hex_81.Def_LatticeLindbladSim_Compressed
import Definitions.hex_1b.hex_67.Def_LatticeLindbladSim_Circuits

set_option autoImplicit false

namespace LatticeLindbladSim

attribute [local instance] Classical.propDecidable

/-- **Lemma E.1** (arXiv:2609.36203v1, p. 45). Let `n = 2^m`, `n_c = 2^{m_c} − 1`, `ν = 2^{−r}` with
`n n_c ν ≤ 1`, `C^{≤n_c} = {b ∈ {0,1}^n : |b| ≤ n_c}` and
`f_{a,b} = (nν)^{|a∖b| − |b∖a|} ν^{|b∖a|}`. Then (i) `∑_{b ∈ C^{≤n_c}} f_{a,b} ≤ 8` for every `a ∈ C^{≤n_c}`;
(ii) there are constants `C`, `k` such that some unitary on `2(n_c m + m_c) + n_a` qubits, built from at
most `C(2 + m + n_c + r)^k` arbitrary one- and two-qubit gates with `n_a ≤ C(2 + m + n_c + r)^k`,
satisfies `U|ex(a)⟩|0⟩|0⟩_a = 8^{−1/2} ∑_{b ∈ C^{≤n_c}} √f_{a,b} |ex(a)⟩|ex(b)⟩|0⟩_a + |⊥_a⟩` with
`(I ⊗ I ⊗ |0⟩_a⟨0|)|⊥_a⟩ = 0` for every `a ∈ C^{≤n_c}`, where `ex(b)` (Definition 3.14) stores the sorted
0-based positions in `n_c` blocks of `m` bits and the count in `m_c` bits. -/
theorem lemma_E_1 :
    (∀ m mc r : ℕ, ((2 : ℝ) ^ m * ((2 : ℝ) ^ mc - 1) * (2 : ℝ) ^ (-(r : ℤ)) ≤ 1) →
      ∀ a : Fin (2 ^ m) → Fin 2, numExc a ≤ 2 ^ mc - 1 →
        ∑ b ∈ Finset.univ.filter (fun b : Fin (2 ^ m) → Fin 2 => numExc b ≤ 2 ^ mc - 1),
          ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(r : ℤ))) ^ ((setDiffCard a b : ℤ) - setDiffCard b a) *
            ((2 : ℝ) ^ (-(r : ℤ))) ^ setDiffCard b a ≤ 8) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
      ∀ m mc r : ℕ, ((2 : ℝ) ^ m * ((2 : ℝ) ^ mc - 1) * (2 : ℝ) ^ (-(r : ℤ)) ≤ 1) →
        ∃ (na : ℕ) (circ : GCirc (Fin ((2 ^ mc - 1) * m + mc) ⊕
            (Fin ((2 ^ mc - 1) * m + mc) ⊕ Fin na)) (fun _ => 2)),
          (circ.gateCount : ℝ) ≤ C * (2 + m + (2 ^ mc - 1) + r) ^ k ∧
          (na : ℝ) ≤ C * (2 + m + (2 ^ mc - 1) + r) ^ k ∧
          ∀ a : Fin (2 ^ m) → Fin 2, numExc a ≤ 2 ^ mc - 1 →
            ∀ y : RCfg (fun _ : Fin ((2 ^ mc - 1) * m + mc) ⊕
                (Fin ((2 ^ mc - 1) * m + mc) ⊕ Fin na) => 2),
              (∀ i, y (.inr (.inr i)) = 0) →
              circ.unitary y (fun q => match q with
                | .inl i => exBits m mc (2 ^ mc - 1) (onesPos a) i
                | .inr _ => 0) =
                ∑ b : Fin (2 ^ m) → Fin 2,
                  if numExc b ≤ 2 ^ mc - 1 ∧
                      (∀ i, y (.inl i) = exBits m mc (2 ^ mc - 1) (onesPos a) i) ∧
                      (∀ i, y (.inr (.inl i)) = exBits m mc (2 ^ mc - 1) (onesPos b) i) then
                    ((Real.sqrt (((2 : ℝ) ^ m * (2 : ℝ) ^ (-(r : ℤ))) ^
                        ((setDiffCard a b : ℤ) - setDiffCard b a) *
                        ((2 : ℝ) ^ (-(r : ℤ))) ^ setDiffCard b a / 8) : ℝ) : ℂ)
                  else 0 := by sorry

end LatticeLindbladSim
