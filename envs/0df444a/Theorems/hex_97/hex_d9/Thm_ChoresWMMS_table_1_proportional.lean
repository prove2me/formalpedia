-- Prove2me | Theorems.hex_97.hex_d9.Thm_ChoresWMMS_table_1_proportional
-- name    : ChoresWMMS.table_1_proportional
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:36:33.222036+00:00
-- url     : https://prove2.me/theorems/97d9aca5-a0d5-55ac-970b-3f883d17fdad
-- title:
--   Table 1: the left profile has a unique, exactly proportional PROP allocation; the right profile has none
-- statement:
--   This formalizes the proportionality remarks on Table 1 (Section 1, p. 2; Section 2.1, p. 5). There are two agents with weights $w_1=1-\epsilon$, $w_2=\epsilon$ and two chores $e_1,e_2$, where $0<\epsilon<\tfrac12$. An allocation $(A_1,A_2)$ is PROP if
--
--   $$
--   v_i(A_i)\le w_i\,v_i(M)\qquad\text{for } i=1,2 .
--   $$
--
--   1. **Left profile** ($v_i(e_1)=1-\epsilon$, $v_i(e_2)=\epsilon$ for both agents). An allocation is PROP if and only if $e_1$ goes to $a_1$ and $e_2$ goes to $a_2$. This allocation is *exactly proportional*:
--   $$
--   v_i(A_i)=w_i\,v_i(M)\qquad(i=1,2).
--   $$
--   2. **Right profile** ($v_i(e)=\tfrac12$ for every agent and item). No allocation is PROP: under every allocation, some agent $i$ has $v_i(A_i)>w_i\,v_i(M)$.
--
--   The paper says that in the left situation "it is more reasonable to allocate $e_1$ to $a_1$ and $e_2$ to $a_2$, as this allocation is exactly proportional to their weights". It also observes in Section 2.1 that "achieving PROP is often impossible". The right profile is such an instance, and it motivates relaxing PROP to WMMS.
--
--   **Formalization Note** Agents and items are `Fin 2`, so index $0$ is $a_1$ or $e_1$ and index $1$ is $a_2$ or $e_2$. An allocation is a map `A : Fin 2 → Fin 2` from items to agents, and the exactly proportional allocation is the identity map. The bound $\epsilon<\tfrac12$ is used only in part 2 and in the "only if" direction of part 1.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 1, p. 2 and Table 1: 'in the left situation, it is more reasonable to allocate e1 to a1 and e2 to a2, as this allocation is exactly proportional to their weights'; Section 2.1, p. 5: PROP definition and 'achieving PROP is often impossible'.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem table_1_proportional (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    (∀ A : Fin 2 → Fin 2,
      (∀ i, (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : Instance (Fin 2) (Fin 2)).cost i
          (bundle A i) ≤
        (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : Instance (Fin 2) (Fin 2)).w i *
        (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : Instance (Fin 2) (Fin 2)).cost i univ) ↔
        A 0 = 0 ∧ A 1 = 1) ∧
    (∀ i, (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : Instance (Fin 2) (Fin 2)).cost i
          (bundle (fun e => e) i) =
        (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : Instance (Fin 2) (Fin 2)).w i *
        (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : Instance (Fin 2) (Fin 2)).cost i univ) ∧
    (∀ A : Fin 2 → Fin 2, ∃ i,
      (⟨![1 - ε, ε], fun _ _ => 1 / 2⟩ : Instance (Fin 2) (Fin 2)).w i *
        (⟨![1 - ε, ε], fun _ _ => 1 / 2⟩ : Instance (Fin 2) (Fin 2)).cost i univ <
      (⟨![1 - ε, ε], fun _ _ => 1 / 2⟩ : Instance (Fin 2) (Fin 2)).cost i
          (bundle A i)) := by sorry

end ChoresWMMS
