-- Prove2me | Theorems.hex_d5.hex_7d.Thm_ChanTomoPT_lemma_7_2
-- name    : ChanTomoPT.lemma_7_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:38:54.556481+00:00
-- url     : https://prove2.me/theorems/d57d641e-c00b-5a33-9f9e-3c1d4ae49161
-- title:
--   Lemma 7.2 — dim span{Σ_{|S|=m} |ψ⟩^{⊗S}|0⟩^{⊗[n]∖S}} = (dim Π + m − 1 choose m)
-- statement:
--   Let $n\ge m\ge1$, $H_i\cong\mathbb C^d$, and $\Pi\subseteq\mathrm{span}\{|1\rangle,\dots,|d-1\rangle\}$. For $A=\mathrm{span}\{\sum_{|S|=m}|\psi\rangle^{\otimes S}\otimes|0\rangle^{\otimes[n]\setminus S}:|\psi\rangle\in\Pi\}$, $\dim A=\binom{\dim\Pi+m-1}{m}$.
--
--   Differences from the source:
--   - encoding: vectors of ⊗ H_i, subspace Π ⊥ |0⟩ → functions on Fin n → Fin d; Π a subspace whose vectors have zero 0-coordinate; d ≥ 1; reason: Lean encoding; |0⟩ requires d ≥ 1
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 7.2, p. 66

import Mathlib

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 7.2** (arXiv:2604.17369v2, Lemma 7.2, p. 66). Let `n ≥ m` be positive integers,
`H_i ≅ ℂ^d` for `i ∈ [n]` with orthonormal basis `{|0⟩, …, |d−1⟩}`, and `Π ⊆ span{|1⟩, …, |d−1⟩}`
a subspace orthogonal to `|0⟩`. Let
`A = span{∑_{S ⊆ [n], |S| = m} |ψ⟩^{⊗S} ⊗ |0⟩^{⊗[n]∖S} | |ψ⟩ ∈ Π}`. Then
`dim(A) = (dim(Π) + m − 1 choose m)`.

A vector of `⊗_i H_i` is a function on `Fin n → Fin d`; `|ψ⟩^{⊗S} ⊗ |0⟩^{⊗[n]∖S}` has the entry
`∏_{j∈S} ψ(x_j) · ∏_{j∉S} [x_j = 0]` at `x`. `Π` is a subspace of `ℂ^d` all of whose vectors have
zero `|0⟩`-coordinate (`d ≥ 1` so that `|0⟩` exists). -/
theorem lemma_7_2 (n m d : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hd : 0 < d) (Pi0 : Submodule ℂ (Fin d → ℂ))
    (hPi : ∀ ψ ∈ Pi0, ψ ⟨0, hd⟩ = 0) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun ψ : Pi0 => fun x : Fin n → Fin d =>
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = m),
          ∏ j, if j ∈ S then (ψ : Fin d → ℂ) (x j) else if x j = ⟨0, hd⟩ then (1 : ℂ) else 0)) =
      Nat.choose (Module.finrank ℂ Pi0 + m - 1) m := by sorry

end ChanTomoPT
