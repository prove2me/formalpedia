-- Prove2me | Theorems.hex_d6.hex_9d.Thm_GaussFlowTest_lemma_D_9
-- name    : GaussFlowTest.lemma_D_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:38:49.131351+00:00
-- url     : https://prove2.me/theorems/d69d5dda-fc3c-5842-955d-d7b7e747fcb4
-- title:
--   Lemma D.9 — $J_{j,k}^\dagger\Gamma(O)J_{i,k}=O_{j,i}^kI$ and $\frac1q\|PD(\Omega^{\otimes q})[\eta_k]\|^2=\frac1q\sum_{i,j}\mathbb E_O[O_{j,i}^k]$
-- statement:
--   Let $O$ be a real orthogonal $q\times q$ matrix acting on the copy labels by $\Gamma(O)$ — on bosonic Fock space $\Gamma(I_n\otimes O)$ ($a^\dagger_{\mu,i}\mapsto\sum_jO_{j,i}a^\dagger_{\mu,j}$, (D.105)), on fermionic Fock space the parity-dressed action of $O\in SO(q)$ — and let $J_{i,k}\eta=\Omega^{\otimes(i-1)}\otimes\eta\otimes\Omega^{\otimes(q-i)}$ for $k$-particle $\eta$ (D.102), $k\ge1$. Then $J_{j,k}^\dagger\Gamma(O)J_{i,k}=O_{j,i}^k I$ on the one-copy $k$-particle space (D.103). If $P=\mathbb E_O[\Gamma(O)]$ is the Haar average over a compact group of such rotations and $\|\eta_k\|=1$, then $\frac1q\|PD(\Omega^{\otimes q})[\eta_k]\|^2=\frac1q\sum_{i,j}\mathbb E_O[O_{j,i}^k]$ (D.104).
--
--   Differences from the source:
--   - encoding: Fock space $F_n$ and the families $G,G_0,C$ → $\ell^2(\mathrm{Fin}\,n\to\mathbb N)$ and the published `GaussTesting.Gb`, `Gb0`, `Coh` (all phases, no energy bound); reason: same objects
--   - encoding: Haar averages of copy rotations $\Gamma(I_n\otimes O)$ → the projectors onto the vectors unchanged by the rotations, written through Bargmann functions ($F(z)\mapsto F(zO)$); reason: the Haar average of a unitary representation is the projector onto its fixed vectors ((C.10), (F.11)-(F.12)); Bargmann functions determine vectors
--   - encoding: Haar probability measure on a compact group of rotations → a compact set of orthogonal matrices closed under products and containing $I$, with a probability measure carried by it and invariant under left multiplication (unique: Haar); reason: characterization of Haar measure on a compact group
--   - reading: fermionic $\Gamma(O)$ for a real orthogonal $O$ → $O\in SO(q)$, $\Gamma(O)=\exp(\sum_{a<b}A_{ab}J_{a,b})$ for antisymmetric $A$ with $e^A=O$; reason: the paper defines the fermionic copy action only for $SO(q)$ (Lemma E.11, (E.76)-(E.78))
-- source:
--   arXiv:2609.40270v1, Lemma D.9, p. 35

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson
import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion

namespace GaussFlowTest

open GaussTesting FermiCap.Gaussian Asymptotics
/-- **Lemma D.9** (transition amplitudes under copy rotations), arXiv:2609.40270v1, p. 35.
For a real orthogonal copy mixing `O` with unitary action `Γ(O)` (bosons: `Γ(I_n ⊗ O)`; fermions: the
parity-dressed action, `O ∈ SO(q)`) and `J_{i,k}η = Ω^{⊗i} ⊗ η ⊗ Ω^{⊗(q−i−1)}` (D.102):
`J_{j,k}† Γ(O) J_{i,k} = O_{j,i}^k I` on the one-copy `k`-particle space (D.103). If `P = E_O[Γ(O)]`
averages a compact group of such rotations (Haar probability `μ`) and `η_k` is a unit `k`-particle
vector, then `(1/q)‖P D(Ω^{⊗q})[η_k]‖² = (1/q) ∑_{i,j} E_O[O_{j,i}^k]` (D.104).

**Formalization Note.** `J_{j,k}† F` is the slice `y ↦ F(vacuum on all copies except j, y on copy
j)`. The Haar average of a unitary representation is the projector onto its fixed vectors ((C.10)),
so `P` is written as that projector. `μ` is the Haar probability measure of the compact group `𝒢`:
a probability measure carried by `𝒢` and invariant under left multiplication by `𝒢` (unique). The
group and `μ` live on the entry arrays `Fin q → Fin q → ℝ` (`Matrix.of` converts). -/
theorem lemma_D_9 :
    (∀ (n q k : ℕ), 1 ≤ k → ∀ O ∈ Matrix.orthogonalGroup (Fin q) ℝ, ∀ (i j : Fin q)
      (η : Ell2 (Fin n → ℕ)), IsKPhoton k η →
      ∀ G : Ell2 (Fin q → Fin n → ℕ), IsCopyRot O (prodVec (Function.update (fun _ => bvac n) i η)) G →
        ∀ y : Fin n → ℕ, G (Function.update (fun _ => 0) j y) = ((O j i : ℝ) : ℂ) ^ k * η y) ∧
    (∀ (n q k : ℕ), 1 ≤ k → ∀ O ∈ Matrix.specialOrthogonalGroup (Fin q) ℝ, ∀ (i j : Fin q)
      (η : Ell2 (Qubits n)), (∀ x, occNum x ≠ k → η x = 0) →
      ∀ U, IsFermiCopyRot n q O U →
        ∀ y : Qubits n, U.mulVec (fun x => prodVec (Function.update (fun _ => fvac n) i η) x)
          (Function.update (fun _ => fun _ => 0) j y) = ((O j i : ℝ) : ℂ) ^ k * η y) ∧
    (∀ (n q k : ℕ), 1 ≤ k → ∀ (Gp : Set (Fin q → Fin q → ℝ)) (μ : MeasureTheory.Measure (Fin q → Fin q → ℝ)),
      (∀ O ∈ Gp, Matrix.of O ∈ Matrix.orthogonalGroup (Fin q) ℝ) → IsCompact Gp →
      Matrix.of.symm 1 ∈ Gp → (∀ O ∈ Gp, ∀ O' ∈ Gp, Matrix.of.symm (Matrix.of O * Matrix.of O') ∈ Gp) →
      MeasureTheory.IsProbabilityMeasure μ → μ Gpᶜ = 0 →
      (∀ O ∈ Gp, ∀ s, MeasurableSet s →
        μ ((fun O' => Matrix.of.symm (Matrix.of O * Matrix.of O')) ⁻¹' s) = μ s) →
      ∀ η : Ell2 (Fin n → ℕ), IsKPhoton k η → ‖η‖ = 1 →
        (1 / (q : ℝ)) * ‖proj (rotFixed n q (Matrix.of '' Gp)) (dTensor q (bvac n) η)‖ ^ 2 =
          (1 / (q : ℝ)) * ∑ i : Fin q, ∑ j : Fin q, ∫ O, (O j i) ^ k ∂μ) ∧
    (∀ (n q k : ℕ), 1 ≤ k → ∀ (Gp : Set (Fin q → Fin q → ℝ)) (μ : MeasureTheory.Measure (Fin q → Fin q → ℝ)),
      (∀ O ∈ Gp, Matrix.of O ∈ Matrix.specialOrthogonalGroup (Fin q) ℝ) → IsCompact Gp →
      Matrix.of.symm 1 ∈ Gp → (∀ O ∈ Gp, ∀ O' ∈ Gp, Matrix.of.symm (Matrix.of O * Matrix.of O') ∈ Gp) →
      MeasureTheory.IsProbabilityMeasure μ → μ Gpᶜ = 0 →
      (∀ O ∈ Gp, ∀ s, MeasurableSet s →
        μ ((fun O' => Matrix.of.symm (Matrix.of O * Matrix.of O')) ⁻¹' s) = μ s) →
      ∀ η : Ell2 (Qubits n), (∀ x, occNum x ≠ k → η x = 0) → ‖η‖ = 1 →
        (1 / (q : ℝ)) * ‖proj (commonFix (fun p : {U // ∃ O ∈ Gp, IsFermiCopyRot n q (Matrix.of O) U} => p.1))
            (dTensor q (fvac n) η)‖ ^ 2 =
          (1 / (q : ℝ)) * ∑ i : Fin q, ∑ j : Fin q, ∫ O, (O j i) ^ k ∂μ) := by sorry

end GaussFlowTest
