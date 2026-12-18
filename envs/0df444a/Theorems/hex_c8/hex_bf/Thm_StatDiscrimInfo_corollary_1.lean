-- Prove2me | Theorems.hex_c8.hex_bf.Thm_StatDiscrimInfo_corollary_1
-- name    : StatDiscrimInfo.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:40:53.823091+00:00
-- url     : https://prove2.me/theorems/c8bf5846-f0f5-52ff-a62a-fe8aa564f603
-- title:
--   Corollary 1 — for an under-perceived population new MLR information raises average pay at every monotone firm
-- statement:
--   **Corollary 1.** Fix $p$, $q$ and $\langle S',\pi'\rangle\succsim_G\langle S,\pi\rangle$ with $\langle S',\pi'\rangle$ MLR. If $p\succsim_{LR}q$, then $W_A(p,q,\langle S',\pi'\rangle)\ge W_A(p,q,\langle S,\pi\rangle)$ for any monotone firm $A\subset\mathcal A_M$.
--
--   Differences from the source:
--   - encoding: skill types Θ: a finite subset of ℝ with |Θ| ⩾ 2 → a finite linearly ordered type Θ with [Nontrivial Θ]; reason: only the order of Θ enters any definition; every finite linear order is order-isomorphic to a finite subset of ℝ, and Nontrivial is |Θ| ⩾ 2
--   - encoding: MLR signal set S′ ⊂ ℝ → a finite type S′ with a linear order; reason: MLR uses only the order of the signals; every finite linear order is order-isomorphic to a finite subset of ℝ
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, Corollary 1, p. 15 (PDF 15)

import Mathlib
import Definitions.hex_02.hex_d4.Def_StatDiscrimInfo_AvgPay
import Definitions.hex_25.hex_6d.Def_StatDiscrimInfo_GarblingMLR
import Definitions.hex_4a.hex_5d.Def_StatDiscrimInfo_LROrder

namespace StatDiscrimInfo

/-- **Corollary 1** (arXiv:2508.20053v3, Corollary 1, p. 15). Fix a skill distribution `p`, a
perception `q`, and signal structures `⟨S',π'⟩ ≿_G ⟨S,π⟩` with `⟨S',π'⟩` MLR. If the population is
under-perceived (`p ≿_LR q`), then `W_A(p, q, ⟨S',π'⟩) ⩾ W_A(p, q, ⟨S,π⟩)` for any monotone firm
`A ⊂ 𝒜_M`. -/
theorem corollary_1 {Θ : Type*} [Fintype Θ] [LinearOrder Θ] [Nontrivial Θ]
    {S S' : Type*} [Fintype S] [Fintype S'] [LinearOrder S']
    (p q : FullSupportDist Θ) (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S')
    (hG : MoreInformative σ' σ) (hMLR : IsMLR σ') (hpq : LRge p q) :
    ∀ A : Firm Θ, A.IsMonotone → avgPay A p q σ ≤ avgPay A p q σ' := by sorry

end StatDiscrimInfo
