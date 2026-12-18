-- Prove2me | Theorems.hex_b0.hex_da.Thm_StatDiscrimInfo_proposition_2
-- name    : StatDiscrimInfo.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:57.762958+00:00
-- url     : https://prove2.me/theorems/b0da5c09-1789-5efd-9d05-f22598c24959
-- title:
--   Proposition 2 — none of the properties (i)-(v) of Proposition 1 can be dropped
-- statement:
--   **Proposition 2.** Consider tuples $(A,p,q_I,q_J,\langle S,\pi\rangle,\langle S',\pi'\rangle)$ with $q_I\succsim_{LR}q_J$ and $\langle S',\pi'\rangle\succsim_G\langle S,\pi\rangle$. For each of the properties (i)-(v) of Proposition 1 there is a tuple which violates that property, satisfies the other four, and violates (⋆). The tuple includes its finite type space $\Theta$ (the paper's witnesses use $\Theta=\{0,1\}$ and $\{0,1,2\}$).
--
--   Differences from the source:
--   - encoding: a tuple over the paper's type space, a finite Θ ⊂ ℝ with |Θ| ⩾ 2 → ∃ a finite linearly ordered type Θ : Type with [Nontrivial Θ] as part of the tuple; reason: only the order of Θ enters; every finite linear order is order-isomorphic to a finite subset of ℝ; the witnesses use Θ = {0,1} and {0,1,2}
--   - encoding: finite signal sets S and S′ ⊂ ℝ → finite types S, S′ : Type, with a linear order on S′; reason: every finite set has a copy in Type 0; MLR uses only the order of S′
--   - generalization: property (v) satisfied / violated by the tuple (it depends on the garbling kernel and the selections) → satisfied for every pair of kernels and every selection (SlightAtBoth); violated for every pair of kernels and every selection (NotSlightAtBoth); reason: the uniform forms imply the property under any fixed choice of kernel and selections, so the Lean statement implies the source's
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, Proposition 2, p. 22 (PDF 22); proof in Appendix D, pp. 30-31

import Mathlib
import Definitions.hex_cc.hex_f1.Def_StatDiscrimInfo_Prop1Properties
import Definitions.hex_99.hex_65.Def_StatDiscrimInfo_NarrowsGap
import Definitions.hex_4a.hex_5d.Def_StatDiscrimInfo_LROrder

namespace StatDiscrimInfo

/-- **Proposition 2** (arXiv:2508.20053v3, Proposition 2, p. 22; proof in Appendix D, pp. 30-31).
Consider tuples `(A, p, q_I, q_J, ⟨S,π⟩, ⟨S',π'⟩)` with `q_I ≿_LR q_J` and `⟨S',π'⟩ ≿_G ⟨S,π⟩`. For
each of the properties (i)-(v) of Proposition 1 — (i) `A ⊂ 𝒜_M`, (ii) `⟨S',π'⟩` is MLR,
(iii) `q_I ≿_LR p`, (iv) `p ≿_LR q_J`, (v) `⟨S',π'⟩` is slightly more informative than `⟨S,π⟩` at
both `q_I` and `q_J` — there is a tuple (on some finite linearly ordered type space `Θ` with
`|Θ| ⩾ 2`, signal sets `S`, `S' ⊂ ℝ`) which violates that property, satisfies the other four, and
violates (⋆). Property (v) is required in its strongest forms: where it is satisfied it holds for
every garbling kernel and every selection (`SlightAtBoth`); where it is violated it fails for every
garbling kernel and every selection (`NotSlightAtBoth`). -/
theorem proposition_2 :
    -- (i) fails
    (∃ (Θ : Type) (_ : Fintype Θ) (_ : LinearOrder Θ) (_ : Nontrivial Θ) (A : Firm Θ)
        (p qI qJ : FullSupportDist Θ) (S S' : Type) (_ : Fintype S) (_ : Fintype S')
        (_ : LinearOrder S') (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S'),
        LRge qI qJ ∧ MoreInformative σ' σ ∧
        ¬ A.IsMonotone ∧ IsMLR σ' ∧ LRge qI p ∧ LRge p qJ ∧ SlightAtBoth A qI qJ σ σ' ∧
        ¬ NarrowsGap A p qI qJ σ σ') ∧
    -- (ii) fails
    (∃ (Θ : Type) (_ : Fintype Θ) (_ : LinearOrder Θ) (_ : Nontrivial Θ) (A : Firm Θ)
        (p qI qJ : FullSupportDist Θ) (S S' : Type) (_ : Fintype S) (_ : Fintype S')
        (_ : LinearOrder S') (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S'),
        LRge qI qJ ∧ MoreInformative σ' σ ∧
        A.IsMonotone ∧ ¬ IsMLR σ' ∧ LRge qI p ∧ LRge p qJ ∧ SlightAtBoth A qI qJ σ σ' ∧
        ¬ NarrowsGap A p qI qJ σ σ') ∧
    -- (iii) fails
    (∃ (Θ : Type) (_ : Fintype Θ) (_ : LinearOrder Θ) (_ : Nontrivial Θ) (A : Firm Θ)
        (p qI qJ : FullSupportDist Θ) (S S' : Type) (_ : Fintype S) (_ : Fintype S')
        (_ : LinearOrder S') (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S'),
        LRge qI qJ ∧ MoreInformative σ' σ ∧
        A.IsMonotone ∧ IsMLR σ' ∧ ¬ LRge qI p ∧ LRge p qJ ∧ SlightAtBoth A qI qJ σ σ' ∧
        ¬ NarrowsGap A p qI qJ σ σ') ∧
    -- (iv) fails
    (∃ (Θ : Type) (_ : Fintype Θ) (_ : LinearOrder Θ) (_ : Nontrivial Θ) (A : Firm Θ)
        (p qI qJ : FullSupportDist Θ) (S S' : Type) (_ : Fintype S) (_ : Fintype S')
        (_ : LinearOrder S') (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S'),
        LRge qI qJ ∧ MoreInformative σ' σ ∧
        A.IsMonotone ∧ IsMLR σ' ∧ LRge qI p ∧ ¬ LRge p qJ ∧ SlightAtBoth A qI qJ σ σ' ∧
        ¬ NarrowsGap A p qI qJ σ σ') ∧
    -- (v) fails
    (∃ (Θ : Type) (_ : Fintype Θ) (_ : LinearOrder Θ) (_ : Nontrivial Θ) (A : Firm Θ)
        (p qI qJ : FullSupportDist Θ) (S S' : Type) (_ : Fintype S) (_ : Fintype S')
        (_ : LinearOrder S') (σ : SignalStructure Θ S) (σ' : SignalStructure Θ S'),
        LRge qI qJ ∧ MoreInformative σ' σ ∧
        A.IsMonotone ∧ IsMLR σ' ∧ LRge qI p ∧ LRge p qJ ∧ NotSlightAtBoth A qI qJ σ σ' ∧
        ¬ NarrowsGap A p qI qJ σ σ') := by sorry

end StatDiscrimInfo
