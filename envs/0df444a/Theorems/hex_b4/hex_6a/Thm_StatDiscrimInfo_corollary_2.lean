-- Prove2me | Theorems.hex_b4.hex_6a.Thm_StatDiscrimInfo_corollary_2
-- name    : StatDiscrimInfo.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:03.19913+00:00
-- url     : https://prove2.me/theorems/b46ac4ca-fd1e-5c8f-a4dc-7a402db21fb5
-- title:
--   Corollary 2 — a more favorably perceived and more informative population is paid more when the other is under-perceived
-- statement:
--   **Corollary 2.** Two populations $I$, $J$ share the skill distribution $p$, with perceptions $q_I$, $q_J$ and signal structures $\langle S_I,\pi_I\rangle$, $\langle S_J,\pi_J\rangle$. If $\langle S_I,\pi_I\rangle$ is MLR, $p\succsim_{LR}q_J$, $q_I\succsim_{LR}q_J$ and $\langle S_I,\pi_I\rangle\succsim_G\langle S_J,\pi_J\rangle$, then $W_A(p,q_I,\langle S_I,\pi_I\rangle)\ge W_A(p,q_J,\langle S_J,\pi_J\rangle)$ for any monotone firm $A\subset\mathcal A_M$.
--
--   Differences from the source:
--   - encoding: skill types Θ: a finite subset of ℝ with |Θ| ⩾ 2 → a finite linearly ordered type Θ with [Nontrivial Θ]; reason: only the order of Θ enters any definition; every finite linear order is order-isomorphic to a finite subset of ℝ, and Nontrivial is |Θ| ⩾ 2
--   - encoding: MLR signal set S_I ⊂ ℝ → a finite type S_I with a linear order; reason: MLR uses only the order of the signals; every finite linear order is order-isomorphic to a finite subset of ℝ
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, Corollary 2, pp. 17-18 (PDF 17-18)

import Mathlib
import Definitions.hex_02.hex_d4.Def_StatDiscrimInfo_AvgPay
import Definitions.hex_25.hex_6d.Def_StatDiscrimInfo_GarblingMLR
import Definitions.hex_4a.hex_5d.Def_StatDiscrimInfo_LROrder

namespace StatDiscrimInfo

/-- **Corollary 2** (arXiv:2508.20053v3, Corollary 2, pp. 17-18). Two populations `I`, `J` share the
skill distribution `p` and have perceptions `q_I`, `q_J` and signal structures `⟨S_I,π_I⟩`,
`⟨S_J,π_J⟩`. If `⟨S_I,π_I⟩` is MLR, `p ≿_LR q_J`, `q_I ≿_LR q_J` and `⟨S_I,π_I⟩ ≿_G ⟨S_J,π_J⟩`, then
`W_A(p, q_I, ⟨S_I,π_I⟩) ⩾ W_A(p, q_J, ⟨S_J,π_J⟩)` for any monotone firm `A ⊂ 𝒜_M`. -/
theorem corollary_2 {Θ : Type*} [Fintype Θ] [LinearOrder Θ] [Nontrivial Θ]
    {SI SJ : Type*} [Fintype SI] [Fintype SJ] [LinearOrder SI]
    (p qI qJ : FullSupportDist Θ) (σI : SignalStructure Θ SI) (σJ : SignalStructure Θ SJ)
    (hMLR : IsMLR σI) (hJ : LRge p qJ) (hIJ : LRge qI qJ) (hG : MoreInformative σI σJ) :
    ∀ A : Firm Θ, A.IsMonotone → avgPay A p qJ σJ ≤ avgPay A p qI σI := by sorry

end StatDiscrimInfo
