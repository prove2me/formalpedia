-- Prove2me | Theorems.hex_a9.hex_6b.Thm_QCMIRecon_lemma_8
-- name    : QCMIRecon.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:13.161894+00:00
-- url     : https://prove2.me/theorems/a96b0631-aeb4-56c8-a607-1d3f4ddc27ce
-- title:
--   Lemma 8 — a permutation-invariant $\Lambda:B^n\to B^nC^n$ satisfies $\Lambda(\pi)\le\mathrm{poly}(n)\int\mathcal E^{\otimes n}(\pi)\mu(d\mathcal E)$
-- statement:
--   Let $B,C$ be finite-dimensional systems. There are a constant $K$ and an exponent $k$, depending only on $B$ and $C$, such that for every $n\ge1$ and every permutation-invariant quantum channel $\Lambda:B^n\to B^nC^n$ ($\Lambda=\tilde\Lambda$, Eq. (36)) there is a probability measure $\mu$ on quantum channels $\mathcal E:B\to BC$ with
--
--   $$
--   (\Lambda\otimes\mathrm{id}_{R^n})(\pi)\le K\,n^k\int(\mathcal E^{\otimes n}\otimes\mathrm{id}_{R^n})(\pi)\,\mu(d\mathcal E)\qquad(32)
--   $$
--
--   for every finite-dimensional reference system $R$ and every state $\pi$ on $B^nR^n$, in the Loewner order. Here $\mu$ is a finite convex combination $\sum_iw_i\delta_{\mathcal E_i}$. With $R$ trivial this is the printed $\Lambda(\pi)\le\mathrm{poly}(n)\int\mathcal E^{\otimes n}(\pi)\mu(d\mathcal E)$ for every state $\pi\in B^n$.
--
--   Differences from the source:
--   - reading: $\mathrm{poly}(n)$ → $K\,n^k$ with $K\in\mathbb R$, $k\in\mathbb N$ depending only on $B$, $C$; reason: a polynomial bound uniform in $\Lambda$ and $\pi$; the proof gives $n^{O(d_B^4d_C^2)}$ via Lemma 7
--   - reading: a measure $\mu$ over quantum operations → a probability measure, chosen after $\Lambda$ and before the state; reason: with an arbitrary finite measure the factor could be absorbed; in the proof $\mu$ comes from Lemma 7's probability measure and does not depend on $\pi$
--   - reading: quantum operation → quantum channel (completely positive, trace preserving; published `WildeQIT.EntBreaking.IsQuantumChannel`); reason: the proof's Jamiołkowski state has $\bar B$-marginal $\tau$, which needs trace preservation; Eq. (36) and Proposition 9 use channels
--   - encoding: $\int\mathcal E^{\otimes n}(\pi)\mu(d\mathcal E)$ → $\sum_iw_i(\mathcal E_i^{\otimes n}\otimes\mathrm{id}_{R^n})(\pi)$ with $w_i\ge0$, $\sum_iw_i=1$; reason: in finite dimension the integral of the bounded continuous map $\mathcal E\mapsto\mathcal E^{\otimes n}$ lies in the convex hull of a compact set, so Carathéodory gives a finite combination; equivalent
--   - generalization: $\Lambda(\pi)$ for states $\pi\in B^n$ → $(\Lambda\otimes\mathrm{id}_{R^n})(\pi)$ for every reference system $R$ and every state $\pi$ on $B^nR^n$, with the same $\mu$; reason: Eq. (37) uses this form; it follows from the same Choi-state inequality (Choi-order domination is completely-positive-order domination), and $R$ a one-point type gives the printed lemma
--   - encoding: $n$ copies → $n\ge1$; reason: $n$ counts copies of $B$; $n=0$ is not a case of the source
-- source:
--   Brandão, Harrow, Oppenheim, Strelchuk, Quantum Conditional Mutual Information, Reconstructed States, and State Redistribution, arXiv:1411.4921v4, Lemma 8, p. 5

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.hex_65.hex_ee.Def_QCMIRecon_Systems
import Definitions.hex_5c.hex_ba.Def_QCMIRecon_TensorPower

open Matrix
open scoped ComplexOrder

namespace QCMIRecon

/-- **Lemma 8** (arXiv:1411.4921v4, Lemma 8, Eq. (32), p. 5). For every permutation-invariant quantum
operation `Λ : B^n → B^nC^n` and every state `π ∈ B^n`,
`Λ(π) ≤ poly(n) ∫ E^{⊗n}(π) µ(dE)`, where `µ` is a measure over quantum operations `E : B → BC`.

Reading: `poly(n) = K · n^k` with `K`, `k` depending only on `B` and `C`; `µ` is a probability
measure, written as a finite convex combination `Σ_i w_i δ_{E_i}` of quantum channels (equivalent in
finite dimension by Carathéodory's theorem), chosen after `Λ` and before the state; `≤` is the
Loewner order. Generalization: the inequality is stated with an arbitrary reference system `R`,
`(Λ ⊗ id_{R^n})(π) ≤ K n^k Σ_i w_i (E_i^{⊗n} ⊗ id_{R^n})(π)` for every state `π` on `B^n R^n`, as used
in Eq. (37); `R` a one-point type gives the printed lemma. -/
theorem lemma_8 (B C : Type) [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] :
    ∃ (K : ℝ) (k : ℕ), ∀ (n : ℕ), 1 ≤ n →
      ∀ Λ : Matrix (Fin n → B) (Fin n → B) ℂ →ₗ[ℂ]
          Matrix ((Fin n → B) × (Fin n → C)) ((Fin n → B) × (Fin n → C)) ℂ,
        WildeQIT.EntBreaking.IsQuantumChannel Λ → IsPermInvariantChannel Λ →
        ∃ (m : ℕ) (w : Fin m → ℝ) (E : Fin m → (Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ)),
          (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
          (∀ i, WildeQIT.EntBreaking.IsQuantumChannel (E i)) ∧
          ∀ (R : Type) [Fintype R] [DecidableEq R]
            (π : Matrix ((Fin n → B) × (Fin n → R)) ((Fin n → B) × (Fin n → R)) ℂ),
            QAlgorithms.IsDensityMatrix π →
            ((((K * (n : ℝ) ^ k : ℝ) : ℂ) •
                ∑ i, (w i : ℂ) • chanTensorId (chanTensorPow n (E i)) π) -
              chanTensorId (⇑Λ) π).PosSemidef := by sorry

end QCMIRecon
