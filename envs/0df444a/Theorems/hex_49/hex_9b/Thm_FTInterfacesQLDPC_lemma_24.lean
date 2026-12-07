-- Prove2me | Theorems.hex_49.hex_9b.Thm_FTInterfacesQLDPC_lemma_24
-- name    : FTInterfacesQLDPC.lemma_24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:51.26062+00:00
-- url     : https://prove2.me/theorems/499bb699-ae06-5254-b0e3-248c1c6c7ec2
-- title:
--   Lemma 24 — multiple rounds of fault-tolerant error correction
-- statement:
--   Assume fault-tolerant error correction according to Definition 23, with threshold $\delta_{\rm th}$ and constants $\beta_1,\beta_2,\kappa,c,c'$. Let $r\ge1$, $s\ge1$, $h\ge1$, let $R$ be a reference system, and let $\mathcal N$ be a channel on $h$ blocks of $C_r$ and $R$ with $|\mathcal N|_{\rm red}\le\beta_1n_r+\beta_2n_r$ on each block. Let $\Phi_{EC_r,s}$ be $s$ consecutive rounds of $\Phi_{EC_r}$ (eq. (53)) and let $0<\delta<\min(\delta_{\rm th},\beta_1/\kappa)$. Then for every choice of the fault channels
--   $$(\tilde{\mathcal T}^{\otimes h}_{\Phi_{EC_r,s}}\otimes\mathcal I[R])\circ\mathcal N\circ(\mathcal E_r^{\otimes h}\otimes\mathcal I[R])=(1-\tau)\,\mathcal N'\circ(\mathcal E_r^{\otimes h}\otimes\mathcal I[R])+\tau\,\mathcal Z\circ\mathcal N\circ(\mathcal E_r^{\otimes h}\otimes\mathcal I[R])$$
--   (eq. (54)), where $\mathcal N'$ is a channel with $|\mathcal N'|_{\rm red}\le\beta_2n_r+\kappa n_r\delta$ on each block, $0\le\tau\le s\,h\,(c\delta)^{c'n_r}$, and $\mathcal Z$ is a channel.
--
--   Because $\kappa\delta<\beta_1$, the corrected noise stays within the range Definition 23 accepts, so the rounds can be repeated: this is the fault-tolerant memory used while other parts of the interface run.
--
--   **Formalization Note** The $s$ rounds on block $i$ are composed with independent fault channels for every round and block.
--
--   Differences from the source:
--   - reading: E_r^{⊗h} with the gauge state η suppressed (eq. (49), arbitrary η) → a gauge state η_i for every block, the statement holds for all of them (quantified after the circuit wherever the statement has one); reason: eq. (49) leaves η arbitrary and the paper drops it from the notation; the proofs compose blocks encoded with different gauge states
--   - reading: the noisy realization under circuit-level stochastic noise (Def. 11) → the identity holds for every admissible choice of the arbitrary fault channels Z at every location; the right-hand side may depend on that choice; reason: Def. 11: Z is an arbitrary channel and can be different in each location
--   - generalization: the standing assumptions of Section 3 on the code family (Lemma 24 is stated for the QLDPC family of Section 3.1) → only Definition 23 is assumed; the code family is arbitrary; reason: the lemma follows from Definition 23 by a union bound over the s rounds; eqs. (44)-(46) are not used, so the statement covers more
--   - encoding: s > 0 rounds, h blocks → s ≥ 1, h ≥ 1; reason: as in eq. (53) and Definition 23
--   - encoding: τ an error probability → 0 ≤ τ ≤ 1; reason: τ weighs a convex mixture of channels
--   - encoding: noise parameter δ < δ_th → 0 < δ < δ_th; reason: Def. 11 takes δ > 0
--   - encoding: a reference system R → any finite-dimensional R (a finite type indexing a basis); reason: all systems in the paper are finite-dimensional
-- source:
--   arXiv:2602.16948v2, Lemma 24, p. 22

import Mathlib
import Definitions.hex_27.hex_50.Def_FTInterfacesQLDPC_Setting

namespace FTInterfacesQLDPC

/-- Lemma 24 (arXiv:2602.16948v2, p. 22), multiple rounds of error correction. Assume
fault-tolerant error correction according to Definition 23, with threshold `δ_th` and constants
`β₁, β₂, κ, c, c'`. Let `N` be a channel on `h` blocks of `C_r` and a reference `R` with
`|N|_red ≤ β₁ n_r + β₂ n_r` on each block. For `s ≥ 1` rounds `Φ_{EC_r,s}` (eq. (53)) applied to
each block, noise parameter `δ < min(δ_th, β₁/κ)` and every choice of the fault channels:
`(T̃_{Φ_{EC_r,s}}^{⊗h} ⊗ I[R]) ∘ N ∘ (E_r^{⊗h} ⊗ I[R]) = (1 - τ) N' ∘ (E_r^{⊗h} ⊗ I[R]) +
τ Z ∘ N ∘ (E_r^{⊗h} ⊗ I[R])` with `|N'|_red ≤ β₂ n_r + κ n_r δ` on each block,
`τ ≤ s h (c δ)^{c' n_r}` and `Z` a channel (eq. (54)). -/
theorem lemma_24 (F : CodeFamily) (E : FTECData F) (hE : E.IsFTEC) :
    ∀ r, 1 ≤ r → ∀ s, 1 ≤ s → ∀ h, 1 ≤ h → ∀ (R : Type) [Fintype R] [DecidableEq R]
      (η : GaugeStates (F.code r) (Fin h))
      (N : Chan (Qb (Fin h × Fin (F.n r)) × R) (Qb (Fin h × Fin (F.n r)) × R)),
      η.Valid → IsChannel N → UnifRedWeightLE (F.code r) (E.β₁ * F.n r + E.β₂ * F.n r) N →
      ∀ δ : ℝ, 0 < δ → δ < min E.δth (E.β₁ / E.κ) →
      ∀ Z : Fin s → Fin h → (E.ec r).circ.Faults, (∀ k i, (E.ec r).circ.ValidFaults (Z k i)) →
      ∃ (τ : ℝ) (N' Zc : Chan (Qb (Fin h × Fin (F.n r)) × R) (Qb (Fin h × Fin (F.n r)) × R)),
        0 ≤ τ ∧ τ ≤ 1 ∧ τ ≤ s * h * (E.c * δ) ^ (E.c' * F.n r) ∧
        IsChannel N' ∧ UnifRedWeightLE (F.code r) (E.β₂ * F.n r + E.κ * F.n r * δ) N' ∧
        IsChannel Zc ∧
        withRef R (blocksChan fun i => iterChan s fun k => (E.ec r).io.noisy δ (Z k i)) ∘ N ∘
            withRef R (encBlocks (F.code r) η) =
          mix τ (N' ∘ withRef R (encBlocks (F.code r) η))
            (Zc ∘ N ∘ withRef R (encBlocks (F.code r) η)) := by sorry

end FTInterfacesQLDPC
