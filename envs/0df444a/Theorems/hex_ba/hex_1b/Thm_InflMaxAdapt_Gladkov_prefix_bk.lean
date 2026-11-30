-- Prove2me | Theorems.hex_ba.hex_1b.Thm_InflMaxAdapt_Gladkov_prefix_bk
-- name    : InflMaxAdapt.Gladkov.prefix_bk
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:58.052797+00:00
-- url     : https://prove2.me/theorems/ba1bc5ab-dcb4-5c63-91b3-5a2506a012de
-- title:
--   Decision-tree BK inequality for explorations
-- statement:
--   Let $\iota$ be a finite index set and $r:\iota\to[0,1]$; random subsets $C\subseteq\iota$ contain each index independently with probability $r_i$. An **exploration** queries indices one at a time: $S_t(C)$ is the set of the first $t$ queried indices, $S_0=\emptyset$, $S_t\subseteq S_{t+1}$, $|S_{t+1}\setminus S_t|\le1$, and the next query only depends on the answers so far ($S_{t+1}(C')=S_{t+1}(C)$ whenever $C'$ and $C$ agree on $S_t(C)$).
--
--   Let $C_1,C_2$ be independent copies, fix $n$, let $S=S_n(C_1)$ and let $C_3=(C_1\cap S)\cup(C_2\setminus S)$ be the configuration that agrees with $C_1$ on the queried indices and with $C_2$ elsewhere. For increasing events $P,Q$,
--   $$\mathbb P\big(\exists I\subseteq C_1,\ J\subseteq C_3:\ I\cap J\cap S=\emptyset,\ P(I),\ Q(J)\big)\le \mathbb P(P)\,\mathbb P(Q).$$
--
--   For $n=0$ this is independence of $C_1$ and $C_2$, and when the exploration queries everything it is the van den Berg–Kesten inequality. It is the decision-tree form of BK that Gladkov uses to prove the three-point inequality $\mathbb P(u\leftrightarrow z,\,v\leftrightarrow z)^2\le 8\,\mathbb P(u\leftrightarrow v)\mathbb P(u\leftrightarrow z)\mathbb P(v\leftrightarrow z)$ (eq. (2) of the mission's source).
-- source:
--   N. Gladkov, 'Percolation inequalities and decision trees', Theorem 6.2 (inequality P(u↔z, v↔z)^2 ≤ 8 P(u↔v)P(u↔z)P(v↔z)) and the decision-tree BK inequality behind it; quoted as eq. (2) in de Azevedo–Hennebelle, Adaptivity Gaps for Influence Maximization, Section 2

import Mathlib
import Definitions.hex_da.hex_1b.Def_InflMaxAdapt_FinBern

namespace InflMaxAdapt
namespace Gladkov

open FinBern

/-- **Decision-tree van den Berg–Kesten inequality for explorations** (Gladkov 2024, Thm. 4.3,
for explorations that query one index at a time and branch on the first configuration only).
`Sq t C` is the set of the first `t` indices queried by an exploration of `C`. For two
independent configurations `C₁, C₂` and increasing events `P, Q`, the probability that `P`
occurs in `C₁` and `Q` occurs in the spliced configuration `splice (Sq n C₁) C₁ C₂` on witness
sets meeting only outside the queried indices is at most `ℙ(P) ℙ(Q)`. -/
theorem prefix_bk {ι : Type} [Fintype ι] [DecidableEq ι] (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (Sq : ℕ → Finset ι → Finset ι)
    (h0 : ∀ C, Sq 0 C = ∅)
    (hmono : ∀ t C, Sq t C ⊆ Sq (t + 1) C)
    (hone : ∀ t C, (Sq (t + 1) C \ Sq t C).card ≤ 1)
    (hstop : ∀ t C C', C ∩ Sq t C = C' ∩ Sq t C → Sq (t + 1) C' = Sq (t + 1) C)
    (P Q : Finset ι → Prop) (hP : ∀ X Y, X ⊆ Y → P X → P Y) (hQ : ∀ X Y, X ⊆ Y → Q X → Q Y)
    [DecidablePred P] [DecidablePred Q] (n : ℕ) :
    ∑ C₁ : Finset ι, ∑ C₂ : Finset ι, pw r C₁ * pw r C₂ *
      (if ∃ I J : Finset ι, I ⊆ C₁ ∧ J ⊆ splice (Sq n C₁) C₁ C₂ ∧ I ∩ J ∩ Sq n C₁ = ∅ ∧
          P I ∧ Q J then (1 : ℝ) else 0) ≤
      (∑ C : Finset ι, pw r C * (if P C then (1 : ℝ) else 0)) *
        ∑ C : Finset ι, pw r C * (if Q C then (1 : ℝ) else 0) := by sorry

end Gladkov
end InflMaxAdapt
