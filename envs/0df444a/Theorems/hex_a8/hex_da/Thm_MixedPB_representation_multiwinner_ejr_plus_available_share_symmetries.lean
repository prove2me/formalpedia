-- Prove2me | Theorems.hex_a8.hex_da.Thm_MixedPB_representation_multiwinner_ejr_plus_available_share_symmetries
-- name    : MixedPB.representation_multiwinner_ejr_plus_available_share_symmetries
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:39:26.883518+00:00
-- url     : https://prove2.me/theorems/a8da0ae1-6697-5f60-8181-b52ec756e462
-- title:
--   Representation, multiwinner EJR+ and available share respect the symmetries
-- statement:
--   This result shows that three more notions of the paper are compatible with the standard symmetries:
--
--   - the **represented fraction** $r(I,S)=|\{i\in N: A_i\cap S\neq\emptyset\}|/n$ (Definition 16);
--   - **multiwinner EJR+** (Definition 10), which requires for every nonempty group $N'$ and every commonly approved $p\notin P^*$ a voter $i\in N'$ with $\lfloor\alpha|N'|B/n\rfloor\le\mu_i(P^*)$;
--   - the **available share** $\alpha=(B_R-c(P_{\mathrm{pre}}))/B$ of a stage (Definition 5).
--
--   The three symmetries act as follows.
--
--   1. **Anonymity.** Let $\tau$ be a permutation of the voters with $A'_i=A_{\tau(i)}$. Then $r(I',S)=r(I,S)$ for every $S$. If moreover costs and budget are unchanged, every outcome satisfying $\alpha$-budget multiwinner EJR+ on $I$ satisfies it on $I'$.
--   2. **Neutrality.** Let $\sigma$ be a bijection of the projects with $A'_i=\sigma(A_i)$. Then $r(I',\sigma(S))=r(I,S)$. If moreover $c'(\sigma(p))=c(p)$ and the budget is unchanged, then:
--      - $\alpha$ is the available share of $(I',B_R,\sigma(P_{\mathrm{pre}}))$ if and only if it is the available share of $(I,B_R,P_{\mathrm{pre}})$;
--      - $\alpha$-budget multiwinner EJR+ of $P^*$ on $I$ implies it for $\sigma(P^*)$ on $I'$.
--   3. **Change of currency.** Let $s>0$, with the same ballots, $c'=s\,c$ and $B(I')=s\,B(I)$. Then $r(I',S)=r(I,S)$. Moreover, $\alpha$ is the available share of $(I',sB_R,P_{\mathrm{pre}})$ if and only if it is the available share of $(I,B_R,P_{\mathrm{pre}})$.
--
--   **Formalization Note** The notions are `representedFraction`, `MultiwinnerEJRPlus` and `AvailableShare`. The relabelings are `τ : Fin n ≃ Fin n` and `σ : P ≃ P`, acting on sets by `Finset.map`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 5 (available budget share), Definition 10 (multiwinner EJR+), Definition 16 (represented fraction).

import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
import Definitions.hex_b7.hex_c3.Def_MixedPB_Multiwinner
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

namespace MixedPB

theorem representation_multiwinner_ejr_plus_available_share_symmetries {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] :
    (∀ (I I' : Instance n P) (τ : Fin n ≃ Fin n),
      (∀ i, I'.approvals i = I.approvals (τ i)) →
      (∀ S, representedFraction I' S = representedFraction I S) ∧
      (I'.cost = I.cost → I'.budget = I.budget → ∀ (α : ℝ) (T : Finset P),
        MultiwinnerEJRPlus I α T → MultiwinnerEJRPlus I' α T)) ∧
    (∀ (I I' : Instance n P) (σ : P ≃ P),
      (∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding) →
      (∀ S, representedFraction I' (S.map σ.toEmbedding) = representedFraction I S) ∧
      ((∀ p, I'.cost (σ p) = I.cost p) → I'.budget = I.budget →
        (∀ (B α : ℝ) (pre : Finset P),
          AvailableShare I' B (pre.map σ.toEmbedding) α ↔ AvailableShare I B pre α) ∧
        ∀ (α : ℝ) (T : Finset P),
          MultiwinnerEJRPlus I α T → MultiwinnerEJRPlus I' α (T.map σ.toEmbedding))) ∧
    (∀ (I I' : Instance n P) (s : ℝ), 0 < s → I'.approvals = I.approvals →
      (∀ p, I'.cost p = s * I.cost p) → I'.budget = s * I.budget →
      (∀ S, representedFraction I' S = representedFraction I S) ∧
      ∀ (B α : ℝ) (pre : Finset P), AvailableShare I' (s * B) pre α ↔ AvailableShare I B pre α) := by sorry

end MixedPB
