-- Prove2me | Theorems.hex_ac.hex_2e.Thm_EisertEntQIT_ClassicalInfo_proposition_5_4
-- name    : EisertEntQIT.ClassicalInfo.proposition_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:26:01.270321+00:00
-- url     : https://prove2.me/theorems/ac2e46aa-9d47-5ea6-ae9f-13c3e80dccea
-- title:
--   Proposition 5.4 (corrected: (5.40) normalized by (n!)⁻²) — 2J Bell pairs, lost order: $D_\leftrightarrow(\sigma)=\sum_jd_j^2p_j\log_2(2j+1)$, $\Delta D_\leftrightarrow\le\Delta I$, equality for J = 1
-- statement:
--   Let Alice and Bob share $n=2J$ pairs of qubits, $J=1,2,\dots$, each in the maximally entangled state $|\psi\rangle=(|00\rangle+|11\rangle)/\sqrt2$, so that the initial state is $|\psi\rangle\langle\psi|^{\otimes n}$ on $\mathcal H=\mathcal H_A\otimes\mathcal H_B$, $\mathcal H_A=\mathcal H_B=(\mathbb C^2)^{\otimes n}$. Both parties lose all classical information about the order of their $n$ particles, so that the state becomes
--   $$\sigma=\frac1{(n!)^2}\sum_{\pi_A,\pi_B\in S_n}(\pi_A\otimes\pi_B)|\psi\rangle\langle\psi|^{\otimes n}(\pi_A\otimes\pi_B)^\dagger\quad(5.40).$$
--   Then
--   1. $D_\leftrightarrow(\sigma)=\sum_{j=0}^Jd_j^2p_j\log_2(2j+1)$ (5.41), where $d_j=\frac{2j+1}{2J+1}\binom{2J+1}{J-j}$ (5.42) and $p_j=(2j+1)/(2^{2J}d_j)$ (5.43);
--   2. $\Delta D_\leftrightarrow/\Delta I\le1$ (5.44), with $\Delta D_\leftrightarrow=D_\leftrightarrow(|\psi\rangle\langle\psi|^{\otimes n})-D_\leftrightarrow(\sigma)$ and $\Delta I=S(\sigma)$; stated as $D_\leftrightarrow(|\psi\rangle\langle\psi|^{\otimes n})\le D_\leftrightarrow(\sigma)+S(\sigma)$;
--   3. with equality for $J=1$: $D_\leftrightarrow(|\psi\rangle\langle\psi|^{\otimes2})=D_\leftrightarrow(\sigma)+S(\sigma)$.
--
--   $D_\leftrightarrow$ is the LOCC-distillable entanglement (footnote 2, p. 22) and $S$ the von Neumann entropy in bits.
--
--   Differences from the source:
--   - correction: σ = ∑_{π_A,π_B∈S_n}(π_A⊗π_B)ρ(π_A⊗π_B) (printed without normalization and without the adjoint) → σ = (n!)^{-2} ∑_{π_A,π_B}(π_A⊗π_B)ρ(π_A⊗π_B)† (forgetOrder); reason: as printed σ has trace (n!)² and is not a state; the proof treats σ as a state (its weights d_j²p_j sum to ∑_j(2j+1)d_j/2^{2J} = 1) and the loss of order is a uniform mixture over the permutations; the adjoint is needed for a conjugation by a non-symmetric permutation unitary (inventory planning note on prop-5.4)
--   - encoding: D↔ (footnote 2, (2.6)–(2.7)): maximal rate, fidelity with "a maximally entangled state" → distillableLOCC: supremum in EReal of the rates of finite-round LOCC protocols, fidelity with d^{-1/2}∑_k|kk⟩; reason: the maximum is a supremum; every maximally entangled reference state is reached by a local unitary, which LOCC contains; same quantity
--   - encoding: d_j = (2j+1)/(2J+1)·binom(2J+1, J−j) → spinMultiplicity J j : ℕ with Nat division; reason: the division is exact (d_j is the dimension of the multiplicity space), so the value is the same
--   - encoding: ΔD↔/ΔI ≤ 1 with ΔD↔ = D↔(initial) − D↔(σ), ΔI = S(σ) → D↔(initial) ≤ D↔(σ) + S(σ) in EReal; reason: no division and no EReal subtraction; equivalent wherever the ratio is defined (ΔI > 0, finite D↔); also meaningful at ΔI = 0
--   - encoding: ΔD↔/ΔI = 1 with ΔD↔ = D↔(initial) − D↔(σ), ΔI = S(σ) → D↔(initial) = D↔(σ) + S(σ) in EReal; reason: no division and no EReal subtraction; equivalent wherever the ratio is defined (ΔI > 0, finite D↔); also meaningful at ΔI = 0
--   - encoding: log (ebits), S(ρ) = −tr[ρ log ρ] → Real.logb 2; published vnEntropy (bits); reason: the book uses base-2 logarithms for entropies and ebits (p. 12)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 5.4, p. 93

import Mathlib
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_21.hex_7d.Def_EisertEntQIT_ClassicalInfo_Basic
import Definitions.hex_61.hex_05.Def_EisertEntQIT_ClassicalInfo_Distillable
import Definitions.hex_c9.hex_f5.Def_EisertEntQIT_ClassicalInfo_Permuted

namespace EisertEntQIT.ClassicalInfo

open ShadowTomography.QuantumLB

/-- **Proposition 5.4** (Eisert, *Entanglement in Quantum Information Theory*,
arXiv:quant-ph/0610253v1, Proposition 5.4, p. 93, PDF 103).

Let Alice and Bob share `n = 2J` pairs of qubits, `J = 1, 2, …`, each in the maximally entangled
state `|ψ⟩ = (|00⟩ + |11⟩)/√2`, so that the initial state is `|ψ⟩⟨ψ|^{⊗n}` on `H_A ⊗ H_B`,
`H_A = H_B = (ℂ²)^{⊗n}`. Both parties lose all classical information about the order of their
particles: `σ = (n!)^{-2} ∑_{π_A, π_B ∈ S_n} (π_A ⊗ π_B)|ψ⟩⟨ψ|^{⊗n}(π_A ⊗ π_B)†` (5.40). Then
* `D↔(σ) = ∑_{j=0}^J d_j² p_j log₂(2j+1)` (5.41), with `d_j = (2j+1)/(2J+1) · binom(2J+1, J−j)` (5.42)
  and `p_j = (2j+1)/(2^{2J} d_j)` (5.43);
* `ΔD↔/ΔI ≤ 1` (5.44), with `ΔD↔ = D↔(|ψ⟩⟨ψ|^{⊗n}) − D↔(σ)` and `ΔI = S(σ)`, stated as
  `D↔(|ψ⟩⟨ψ|^{⊗n}) ≤ D↔(σ) + S(σ)`;
* with equality `D↔(|ψ⟩⟨ψ|^{⊗n}) = D↔(σ) + S(σ)` for `J = 1`. -/
theorem proposition_5_4 (J : ℕ) (hJ : 1 ≤ J) :
    let σ := forgetOrder (EisertEntQIT.ModifiedREE.nCopies (EisertEntQIT.ModifiedREE.pureState bellVec) (2 * J))
    EisertEntQIT.ModifiedREE.distillableLOCC σ =
        ((∑ j ∈ Finset.range (J + 1), (spinMultiplicity J j : ℝ) ^ 2 * weightMaxEnt J j *
          Real.logb 2 (2 * (j : ℝ) + 1) : ℝ) : EReal) ∧
      EisertEntQIT.ModifiedREE.distillableLOCC (EisertEntQIT.ModifiedREE.nCopies (EisertEntQIT.ModifiedREE.pureState bellVec) (2 * J)) ≤
        EisertEntQIT.ModifiedREE.distillableLOCC σ + ((vnEntropy σ : ℝ) : EReal) ∧
      (J = 1 → EisertEntQIT.ModifiedREE.distillableLOCC (EisertEntQIT.ModifiedREE.nCopies (EisertEntQIT.ModifiedREE.pureState bellVec) (2 * J)) =
        EisertEntQIT.ModifiedREE.distillableLOCC σ + ((vnEntropy σ : ℝ) : EReal)) := by sorry

end EisertEntQIT.ClassicalInfo
