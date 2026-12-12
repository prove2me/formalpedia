-- Prove2me | Theorems.hex_6d.hex_67.Thm_LefebvreVariations_efx_two_agents_five_goods
-- name    : LefebvreVariations.efx_two_agents_five_goods
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-12T01:01:31.112419+00:00
-- url     : https://prove2.me/theorems/6d67e5b6-c61a-574f-8bee-46783bd5408a
-- title:
--   Lefebvre's variations — two agents and five goods always admit an EFX allocation
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   Let two agents have additive valuations $a, b \ge 0$ on five goods. Then there always exists a bundle $S$ of goods for agent $a$ (the complement going to agent $b$) such that the allocation is **EFX**:
--
--   - for every good $g \notin S$, agent $a$ does not envy agent $b$'s bundle after removing any single good: $a(S^c \setminus \{g\}) \le a(S)$ for all $g \in S^c$;
--   - for every good $g \in S$, agent $b$ does not envy agent $a$'s bundle after removing any single good: $b(S \setminus \{g\}) \le b(S^c)$ for all $g \in S$.
--
--   Zero-valued goods are included in the removals, as the definition requires.
--
--   Existence for two agents proceeds by taking a bundle $S$ that is feasible for $b$ (she does not prefer the complement), maximises $a$'s value among feasible bundles, and among those has the largest cardinality; both EFX conditions then follow from maximality.
--
--   **Why this is a Lefebvre variation.** This is the five-good case of the two-agent EFX existence theorem: the general two-agent argument specialised to a concrete finite set of goods, where both maximality choices can be stated and checked directly.
--
--   **Formalization Note.** Bundles are `Finset (Fin 5)`; valuations are summed over bundles and complements with `Finset.sum`.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre.
-- source:
--   Posed by Erwan Lefebvre (series Lefebvre's variations). B. Plaut and T. Roughgarden, Almost envy-freeness with general valuations, SIAM J. Discrete Math. 34 (2020), existence for two agents; the EFX notion is due to Caragiannis, Kurokawa, Moulin, Procaccia, Shah and Wang (2019).

import Mathlib

namespace LefebvreVariations

/-- Two agents with additive valuations `a`, `b` on five goods always admit an EFX allocation.
Agent `a` receives the bundle `S`, agent `b` the complement; EFX means that neither agent values the
other's bundle, after removing any single good from it, above their own bundle. Zero-valued goods
are included in the removals. Source: Plaut and Roughgarden, *Almost envy-freeness with general
valuations*, SIAM J. Discrete Math. 34 (2020), existence for two agents (cited from memory); the
EFX notion is due to Caragiannis, Kurokawa, Moulin, Procaccia, Shah and Wang (2019). -/
theorem efx_two_agents_five_goods (a b : Fin 5 → ℝ) (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g) :
    ∃ S : Finset (Fin 5),
      (∀ g ∈ Sᶜ, ∑ h ∈ Sᶜ.erase g, a h ≤ ∑ h ∈ S, a h) ∧
      (∀ g ∈ S, ∑ h ∈ S.erase g, b h ≤ ∑ h ∈ Sᶜ, b h) := by sorry

end LefebvreVariations
