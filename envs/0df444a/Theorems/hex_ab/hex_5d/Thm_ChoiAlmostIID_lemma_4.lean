-- Prove2me | Theorems.hex_ab.hex_5d.Thm_ChoiAlmostIID_lemma_4
-- name    : ChoiAlmostIID.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:00.253806+00:00
-- url     : https://prove2.me/theorems/ab5d03ef-e8e2-51f9-aa1b-c8e5647323b7
-- title:
--   Lemma 4 (Stinespring dilation of the recovery channel), Eqs. (C8)-(C10)
-- statement:
--   Let $U:\mathcal H_M\to\mathcal H_N=(\mathbb C^2)^{\otimes N}$ be the encoding isometry of an $((N,K,d))$ QECC with $d\ge2t+1$. Then there exist a Hilbert space $\mathcal H_S$, an isometry $\hat R:\mathcal H_N\to\mathcal H_M\otimes\mathcal H_S$ and, for every $E\in\mathcal E^{(N)}_t$, a vector $|\xi_E\rangle_S\in\mathcal H_S$ with $\hat REU=1_M\otimes|\xi_E\rangle_S$. Consequently $\mathcal R(\cdot)=\mathrm{Tr}_S(\hat R(\cdot)\hat R^\dagger)$ is a recovery channel for all $t$-qubit errors (Definition 8).
--
--   Differences from the source:
--   - encoding: ((N, K, d)) QECC with d >= 2t+1; Hilbert space H_S → isometry U from a nonempty finite-dimensional M with (2t+1 : N-infinity) <= d(Image U); H_S = C^S for a finite type S; reason: the distance is N-infinity valued; a Stinespring space of a finite-dimensional channel can be taken finite-dimensional
--   - reading: credited as essentially [36, Proposition 2.2] → stated as this paper's result; reason: the paper restates it with a proof (p. 38)
-- source:
--   arXiv:2610.00442v1, Lemma 4, p. 38

import Mathlib
import Definitions.hex_c0.hex_27.Def_ChoiAlmostIID_QECC

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-- Lemma 4, Eqs. (C8)-(C10), p. 38 (Stinespring dilation of the recovery channel): if
`U : ℋ_M → (ℂ²)^{⊗N}` is the encoding isometry of a code with distance `d ≥ 2t + 1`, there are a
Hilbert space `ℋ_S`, an isometry `R̂ : ℋ_N → ℋ_M ⊗ ℋ_S` and vectors `|ξ_E⟩ ∈ ℋ_S` with
`R̂ E U = 1_M ⊗ |ξ_E⟩` for every `E ∈ ℰ^{(N)}_t`; consequently `ℛ(·) = Tr_S(R̂(·)R̂†)` is a recovery
channel for all `t`-qubit errors. -/
theorem lemma_4 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (N t : ℕ)
    (U : Matrix (Fin N → Fin 2) M ℂ) (hU : IsIsometry U)
    (hd : ((2 * t + 1 : ℕ) : ℕ∞) ≤ codeDistance U) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (Rh : Matrix (M × S) (Fin N → Fin 2) ℂ)
      (ξ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ → S → ℂ),
      IsIsometry Rh ∧
      (∀ E ∈ errSpace (Fin N) t, Rh * E * U = idTensorKet (ξ E)) ∧
      IsCPTP (fun X : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ =>
        WildeQIT.partialTraceRight (Rh * X * Rhᴴ : Matrix (M × S) (M × S) ℂ)) ∧
      IsRecovery (fun X : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ =>
        WildeQIT.partialTraceRight (Rh * X * Rhᴴ : Matrix (M × S) (M × S) ℂ)) U
        (errSpace (Fin N) t : Set (Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)) := by sorry

end ChoiAlmostIID
