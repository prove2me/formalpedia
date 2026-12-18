-- Prove2me | Theorems.hex_b7.hex_24.Thm_StatDiscrimInfo_claim_1
-- name    : StatDiscrimInfo.claim_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:09.485358+00:00
-- url     : https://prove2.me/theorems/b724092d-aff2-50cc-ab4c-ab631a537f2e
-- title:
--   Claim (1) in the proof of Theorem 1 — the expected task value s′ ↦ Σ_θ µ_q(θ|s,s′) â_s(θ) is increasing
-- statement:
--   **Claim (1) in the proof of Theorem 1.** Let $g$ be a garbling kernel from $\langle S',\pi'\rangle$ to $\langle S,\pi\rangle$, let $A\subset\mathcal A_M$, let $\langle S',\pi'\rangle$ be MLR and let $s\mapsto\hat a_s$ be a surplus-maximizing selection for $A$ at $q$ and $\langle S,\pi\rangle$. For each $s\in S$, $s'\mapsto\sum_\theta\mu_q(\theta\mid s,s')\hat a_s(\theta)$ is (weakly) increasing on $S'$, where $\mu_q(\theta\mid s,s')=q_{\langle S',\pi'\rangle}(\theta\mid s')$.
--
--   Differences from the source:
--   - encoding: skill types Θ: a finite subset of ℝ with |Θ| ⩾ 2 → a finite linearly ordered type Θ with [Nontrivial Θ]; reason: only the order of Θ enters any definition; every finite linear order is order-isomorphic to a finite subset of ℝ, and Nontrivial is |Θ| ⩾ 2
--   - encoding: MLR signal set S′ ⊂ ℝ → a finite type S′ with a linear order; reason: MLR uses only the order of the signals; every finite linear order is order-isomorphic to a finite subset of ℝ
--   - reading: µ_q(θ|s,s′) → the posterior q_⟨S′,π′⟩(θ|s′); reason: the proof (p. 28) uses that θ is independent of s given s′ under µ_q; this gives the value at every s′, including pairs with µ_q(s,s′) = 0 where the conditional is undefined
--   - reading: “is increasing” → Monotone (non-decreasing); reason: the proof derives it from first-order stochastic dominance, which gives the weak inequality
--   - generalization: stated inside part (c), which also assumes p ≿_LR q (and reused in part (d) under q ≿_LR p) → no hypothesis relating p and q (p does not occur); reason: the claim does not involve p; the Lean statement specializes to both uses
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, Claim (1) in the proof of Theorem 1, Appendix B, p. 28 (PDF 28)

import Mathlib
import Definitions.hex_c2.hex_00.Def_StatDiscrimInfo_JointSelections

namespace StatDiscrimInfo

/-- **Claim (1) in the proof of Theorem 1** (arXiv:2508.20053v3, Appendix B, p. 28). Let
`⟨S',π'⟩ ≿_G ⟨S,π⟩` with garbling kernel `g`, let the firm be monotone (`A ⊂ 𝒜_M`), let `⟨S',π'⟩`
be MLR, and let `s ↦ â_s` be a surplus-maximizing selection for `A` at perception `q` and `⟨S,π⟩`.
Then for each `s ∈ S` the map `s' ↦ ∑_θ µ_q(θ|s, s') â_s(θ)` is increasing on `S'`, where
`µ_q(θ|s, s') = q_⟨S',π'⟩(θ|s')` (θ is independent of `s` conditional on `s'`). -/
theorem claim_1 {Θ : Type*} [Fintype Θ] [LinearOrder Θ] [Nontrivial Θ]
    {S S' : Type*} [Fintype S] [Fintype S'] [LinearOrder S']
    (A : Firm Θ) (q : FullSupportDist Θ) (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S')
    (g : S → S' → ℝ) (hg : IsGarbling σ' σ g) (â : S → Θ → ℝ) (hâ : IsSelection A q σ â)
    (hA : A.IsMonotone) (hMLR : IsMLR σ') (s : S) :
    Monotone (fun s' : S' => ∑ θ, posterior q σ' s' θ * â s θ) := by sorry

end StatDiscrimInfo
