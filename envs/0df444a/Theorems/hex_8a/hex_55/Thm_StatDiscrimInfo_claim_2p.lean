-- Prove2me | Theorems.hex_8a.hex_55.Thm_StatDiscrimInfo_claim_2p
-- name    : StatDiscrimInfo.claim_2p
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:13.780669+00:00
-- url     : https://prove2.me/theorems/8a5555e9-50e3-5eeb-951d-c2e2cb6ef0c1
-- title:
--   Claim (2′) in the proof of Theorem 1 — under q ≿_LR p, µ_q(·|s) first-order stochastically dominates µ_p(·|s)
-- statement:
--   **Claim (2′) in the proof of Theorem 1.** Let $g$ be a garbling kernel from $\langle S',\pi'\rangle$ to $\langle S,\pi\rangle$ with $\langle S',\pi'\rangle$ MLR, and suppose $q\succsim_{LR}p$. For each $s\in S$, $s'\mapsto\mu_q(s'\mid s)$ first-order stochastically dominates $s'\mapsto\mu_p(s'\mid s)$: $\sum_{t'\le s'}\mu_q(t'\mid s)\le\sum_{t'\le s'}\mu_p(t'\mid s)$ for every $s'\in S'$.
--
--   Differences from the source:
--   - encoding: skill types Θ: a finite subset of ℝ with |Θ| ⩾ 2 → a finite linearly ordered type Θ with [Nontrivial Θ]; reason: only the order of Θ enters any definition; every finite linear order is order-isomorphic to a finite subset of ℝ, and Nontrivial is |Θ| ⩾ 2
--   - encoding: MLR signal set S′ ⊂ ℝ → a finite type S′ with a linear order; reason: MLR uses only the order of the signals; every finite linear order is order-isomorphic to a finite subset of ℝ
--   - reading: first-order stochastic dominance of s′ ↦ µ_q(s′|s) over s′ ↦ µ_p(s′|s) → Σ_{t′ ≤ s′} µ_q(t′|s) ≤ Σ_{t′ ≤ s′} µ_p(t′|s) for every s′; reason: the standard CDF definition on a finite ordered set, as in the proof of claim (2)
--   - generalization: stated inside part (d), which also assumes A ⊂ 𝒜_M → no firm; reason: the claim does not involve A; the Lean statement specializes to the use in the proof
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, Claim (2′) in the proof of Theorem 1, Appendix B, p. 29 (PDF 29)

import Mathlib
import Definitions.hex_c2.hex_00.Def_StatDiscrimInfo_JointSelections
import Definitions.hex_4a.hex_5d.Def_StatDiscrimInfo_LROrder

namespace StatDiscrimInfo

/-- **Claim (2′) in the proof of Theorem 1** (arXiv:2508.20053v3, Appendix B, p. 29). Let `g` be a
garbling kernel from `⟨S',π'⟩` to `⟨S,π⟩` with `⟨S',π'⟩` MLR. If `q ≿_LR p`, then for each `s ∈ S`, `s' ↦ µ_q(s'|s)` first-order stochastically dominates
`s' ↦ µ_p(s'|s)`:
`∑_{t' ⩽ s'} µ_q(t'|s) ⩽ ∑_{t' ⩽ s'} µ_p(t'|s)` for every `s' ∈ S'`. -/
theorem claim_2p {Θ : Type*} [Fintype Θ] [LinearOrder Θ] [Nontrivial Θ]
    {S S' : Type*} [Fintype S] [Fintype S'] [LinearOrder S']
    (p q : FullSupportDist Θ) (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S')
    (g : S → S' → ℝ) (hg : IsGarbling σ' σ g) (hMLR : IsMLR σ') (hpq : LRge q p) (s : S) :
    ∀ s' : S', ∑ t' ∈ Finset.univ.filter (fun t' => t' ≤ s'), muCond q σ' g s t' ≤
      ∑ t' ∈ Finset.univ.filter (fun t' => t' ≤ s'), muCond p σ' g s t' := by sorry

end StatDiscrimInfo
