-- Prove2me | Theorems.hex_76.hex_4a.Thm_StatDiscrimInfo_lemma_1
-- name    : StatDiscrimInfo.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:40:58.108002+00:00
-- url     : https://prove2.me/theorems/764ae299-22c4-5c93-92cc-32f2e434187e
-- title:
--   Lemma 1 — a more favorable perception raises average pay at every monotone firm, and conversely
-- statement:
--   **Lemma 1.** Fix a skill distribution $p$ and perceptions $q$, $q'$. (a) If $q'\succsim_{LR}q$, then for any signal structure $\langle S,\pi\rangle$, $W_A(p,q',\langle S,\pi\rangle)\ge W_A(p,q,\langle S,\pi\rangle)$ for any monotone firm $A\subset\mathcal A_M$. (b) If $q'\not\succsim_{LR}q$, there is a signal structure $\langle S,\pi\rangle$ such that $W_A(p,q',\langle S,\pi\rangle)<W_A(p,q,\langle S,\pi\rangle)$ for any monotone firm $A\subset\mathcal A_M$ (one signal structure for all monotone firms).
--
--   Differences from the source:
--   - encoding: skill types Θ: a finite subset of ℝ with |Θ| ⩾ 2 → a finite linearly ordered type Θ with [Nontrivial Θ]; reason: only the order of Θ enters any definition; every finite linear order is order-isomorphic to a finite subset of ℝ, and Nontrivial is |Θ| ⩾ 2
--   - encoding: the signal structure of (b), a non-empty finite set S → a finite type S : Type (universe 0); (a) quantifies over signal types of any universe; reason: every finite set has a copy in Type 0, so the existential is not restricted
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, Lemma 1, p. 9 (PDF 9); proof in Appendix A, pp. 25-26

import Mathlib
import Definitions.hex_02.hex_d4.Def_StatDiscrimInfo_AvgPay
import Definitions.hex_4a.hex_5d.Def_StatDiscrimInfo_LROrder

universe u v w

namespace StatDiscrimInfo

/-- **Lemma 1** (Escudé, Onuchic, Sinander and Valenzuela-Stookey, arXiv:2508.20053v3, Lemma 1,
p. 9). Fix a skill distribution `p` and two perceptions `q`, `q'`.
(a) If `q' ≿_LR q`, then for any signal structure `⟨S,π⟩`, `W_A(p, q', ⟨S,π⟩) ⩾ W_A(p, q, ⟨S,π⟩)`
for any monotone firm `A ⊂ 𝒜_M`.
(b) If `q' ⋡_LR q`, then there exists a signal structure `⟨S,π⟩` such that
`W_A(p, q', ⟨S,π⟩) < W_A(p, q, ⟨S,π⟩)` for any monotone firm `A ⊂ 𝒜_M` (one signal structure for
all monotone firms). -/
theorem lemma_1 {Θ : Type u} [Fintype Θ] [LinearOrder Θ] [Nontrivial Θ]
    (p q q' : FullSupportDist Θ) :
    (LRge q' q → ∀ (S : Type v) [Fintype S] (σ : SignalStructure Θ S) (A : Firm Θ),
        A.IsMonotone → avgPay A p q σ ≤ avgPay A p q' σ) ∧
    (¬ LRge q' q → ∃ (S : Type) (_ : Fintype S) (σ : SignalStructure Θ S),
        ∀ A : Firm Θ, A.IsMonotone → avgPay A p q' σ < avgPay A p q σ) := by sorry

end StatDiscrimInfo
