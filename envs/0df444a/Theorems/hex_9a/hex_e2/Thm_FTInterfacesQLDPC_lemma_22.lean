-- Prove2me | Theorems.hex_9a.hex_e2.Thm_FTInterfacesQLDPC_lemma_22
-- name    : FTInterfacesQLDPC.lemma_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:40.912628+00:00
-- url     : https://prove2.me/theorems/9ae26e58-a0cd-5db3-a029-4a5e01a04313
-- title:
--   Lemma 22 — subsystem QLDPC codes doubling the logical qubits (corrected: not all m_r zero)
-- statement:
--   Let $C_r$, $r\ge1$, be a QLDPC family of CSS stabilizer codes of type $(n_r,m_r)$ with
--   $$m_r\ge\alpha n_r,\qquad m_r\ge C_2m_{r-1},\qquad d^{(r)}_{\min}\ge\beta n_r,\qquad n_r\le C_1n_{r-1}$$
--   for constants $\alpha,\beta\in(0,1]$ and $C_1\ge C_2>1$, and with $m_r\ge1$ for some $r$. Then there is a subsystem QLDPC code family $\bar C_s$, $s=1,2,\dots$, with $\bar n_s$ physical and $\bar m_s$ protected logical qubits, such that for every $s\ge1$
--   $$\bar m_s=2^s,\qquad\bar m_s\ge\frac{\alpha}{C_1}\bar n_s,\qquad \bar d^{(s)}_{\min}\ge\beta\bar n_s,$$
--   and $\bar n_s\le\frac{2C_1}{\alpha}\bar n_{s-1}$ for every $s\ge2$. Hence the family satisfies eqs. (45)–(47).
--
--   This shows that the standing assumptions on the code family can be met from any family with linear rate and distance, such as quantum Tanner codes.
--
--   **Formalization Note** The QLDPC property of $\bar C_s$ is required uniformly over all levels $s\ge1$.
--
--   Differences from the source:
--   - correction: the family C_r arbitrary (all m_r may vanish) → premise: m_r ≥ 1 for some r ≥ 1; reason: as printed the lemma is false: the family with n_r = m_r = 0 for all r (α = β = 1, C₁ = C₂ = 2) meets every hypothesis, while no code has 2 protected qubits and distance ≥ n̄ (the logical X representatives u₁, u₂, u₁ + u₂ would all have full weight); see DISPROOF.md; excluded: only the families with m_r = 0 for every r; the conclusion is kept for every s ≥ 1
-- source:
--   arXiv:2602.16948v2, Lemma 22, p. 20

import Mathlib
import Definitions.hex_52.hex_82.Def_FTInterfacesQLDPC_Codes

namespace FTInterfacesQLDPC

/-- Lemma 22 (arXiv:2602.16948v2, p. 20), corrected. Let `C_r` (`r ≥ 1`) be a QLDPC family of CSS
stabilizer codes of type `(n_r, m_r)` (no gauge qubits) with `m_r ≥ α n_r`, `m_r ≥ C₂ m_{r-1}`,
`d_min^{(r)} ≥ β n_r`, `n_r ≤ C₁ n_{r-1}` for constants `α, β ∈ (0, 1]`, `C₁ ≥ C₂ > 1`, and not all
`m_r` zero. Then there is a subsystem QLDPC code family `C̄_s`, `s = 1, 2, …` (`n̄_s` physical,
`m̄_s` protected qubits) with `m̄_s = 2^s`, `m̄_s ≥ (α/C₁) n̄_s`, `d̄_min^{(s)} ≥ β n̄_s` for every
`s ≥ 1`, and `n̄_s ≤ (2C₁/α) n̄_{s-1}` for every `s ≥ 2`. -/
theorem lemma_22 (F : CodeFamily) (α β C₁ C₂ : ℝ) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hβ₀ : 0 < β)
    (hβ₁ : β ≤ 1) (hC : C₂ ≤ C₁) (hC₂ : 1 < C₂) (hqldpc : F.IsQLDPC fun r => 1 ≤ r)
    (hg : ∀ r, 1 ≤ r → (F.code r).g = 0)
    (hrate : ∀ r, 1 ≤ r → α * F.n r ≤ F.m r)
    (hgrow : ∀ r, 2 ≤ r → C₂ * F.m (r - 1) ≤ F.m r)
    (hdist : ∀ r, 1 ≤ r → (F.code r).DistanceGE (β * F.n r))
    (hlen : ∀ r, 2 ≤ r → (F.n r : ℝ) ≤ C₁ * F.n (r - 1))
    (hne : ∃ r, 1 ≤ r ∧ 1 ≤ F.m r) :
    ∃ G : CodeFamily, G.IsQLDPC (fun s => 1 ≤ s) ∧
      (∀ s, 1 ≤ s →
        G.m s = 2 ^ s ∧ α / C₁ * G.n s ≤ G.m s ∧ (G.code s).DistanceGE (β * G.n s)) ∧
      ∀ s, 2 ≤ s → (G.n s : ℝ) ≤ 2 * C₁ / α * G.n (s - 1) := by sorry

end FTInterfacesQLDPC
