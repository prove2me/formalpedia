-- Prove2me | Theorems.hex_cf.hex_ab.Thm_ContractMechDesigner_lemma_C_3
-- name    : ContractMechDesigner.lemma_C_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:18:41.836659+00:00
-- url     : https://prove2.me/theorems/cfab3359-6e77-5ce5-aa8d-c1b4707788e8
-- title:
--   Lemma C.3 — intermediary mechanisms and single-item auctions on contracted contributions correspond
-- statement:
--   Fix $t\in\mathbb R^m_+$ and let buyer $i$'s value be $v_i=\langle t,\gamma_i\rangle-c_i$.
--   1. For every truthful (DSIC) mechanism $(x_t,p_t)$ of the intermediary, the auction $x^\dagger(v)=x_t(c)$, $p^\dagger_i(v)=\langle t,\gamma_i\rangle x_{t,i}(c)-p_{t,i}(c)$ is truthful and its expected revenue equals the intermediary's expected utility.
--   2. For every truthful auction $(x^\dagger,p^\dagger)$, the mechanism $x_t(c)=x^\dagger(v)$, $p_{t,i}(c)=\langle t,\gamma_i\rangle x^\dagger_i(v)-p^\dagger_i(v)$ is truthful and its expected utility equals the revenue.
--   3. $v_i$ has law $F_{t,i}$ with $F_{t,i}(z)=F_i(\langle1-t,\gamma_i\rangle+z)$.
--
--   Differences from the source:
--   - reading: 'truthful' → DSIC on the type spaces: costs in $\mathrm{supp}\,G_i$, values in $\mathrm{supp}\,F_{t,i}$; reason: the types are drawn from these laws; the two type spaces correspond under $c\mapsto\langle t,\gamma_i\rangle-c$
--   - encoding: mechanism / auction → rules assumed measurable; reason: so that the expected revenue and utility are genuine expectations
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Lemma C.3, p. 31 (PDF 32)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Lemma C.3, p. 31 (PDF 32): mechanisms of the intermediary and single-item auctions on the
contracted contributions correspond, with equal utility and revenue.

Given a contract `t ∈ ℝ^m_+`, buyer `i`'s value is `v_i = ⟨t, γ_i⟩ − c_i`.
1. A truthful mechanism `M_t = (x_t, p_t)` of the intermediary gives the auction
   `x†(v) = x_t(c)`, `p†_i(v) = ⟨t, γ_i⟩ x_{t,i}(c) − p_{t,i}(c)`, which is truthful and whose revenue
   equals the intermediary's utility.
2. A truthful auction `(x†, p†)` gives the mechanism `x_t(c) = x†(v)`,
   `p_{t,i}(c) = ⟨t, γ_i⟩ x†_i(v) − p†_i(v)`, which is truthful and whose utility equals the revenue.
3. `v_i` has law `F_{t,i}` with CDF `F_{t,i}(z) = F_i(⟨1 − t, γ_i⟩ + z)`.

**Formalization Note.** "Truthful" is DSIC on the type spaces (costs in `supp G_i`, values in
`supp F_{t,i}`, its image under `c ↦ ⟨t, γ_i⟩ − c`). The rules are assumed measurable so that the
expected revenue and utility are genuine expectations. Part 3 uses the statement's form
`F_i(⟨1 − t, γ_i⟩ + z)`; the proof's `⟨1 − t, γ_i⟩γ_i + z` (p. 32) is a typo. -/
theorem lemma_C_3 {n m : ℕ} (I : Instance n m) (t : Fin m → ℝ) (ht : IsContract t) :
    -- 1. mechanism → auction
    (∀ M : Mechanism n, IsDSIC (typeSpace I) M → Measurable M.x → Measurable M.p →
      IsAuctionDSIC (fun i => (contractedLaw I t i).support)
          { x := fun v => M.x (fun j => payment I t j - v j),
            p := fun v i => payment I t i * M.x (fun j => payment I t j - v j) i -
              M.p (fun j => payment I t j - v j) i } ∧
        auctionRevenue (contractedLaw I t)
          { x := fun v => M.x (fun j => payment I t j - v j),
            p := fun v i => payment I t i * M.x (fun j => payment I t j - v j) i -
              M.p (fun j => payment I t j - v j) i } = intermediaryUtility I t M) ∧
    -- 2. auction → mechanism
    (∀ A : Mechanism n, IsAuctionDSIC (fun i => (contractedLaw I t i).support) A →
      Measurable A.x → Measurable A.p →
      IsDSIC (typeSpace I)
          { x := fun c => A.x (fun j => payment I t j - c j),
            p := fun c i => payment I t i * A.x (fun j => payment I t j - c j) i -
              A.p (fun j => payment I t j - c j) i } ∧
        intermediaryUtility I t
          { x := fun c => A.x (fun j => payment I t j - c j),
            p := fun c i => payment I t i * A.x (fun j => payment I t j - c j) i -
              A.p (fun j => payment I t j - c j) i } = auctionRevenue (contractedLaw I t) A) ∧
    -- 3. the CDF of the contracted contribution
    (∀ i z, cdf (contractedLaw I t i) z = cdf (contribLaw I i) (principalShare I t i + z)) := by sorry

end ContractMechDesigner
