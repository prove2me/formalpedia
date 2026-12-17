-- Prove2me | Theorems.hex_6f.hex_33.Thm_CarbonPricingTraffic_lemma_5_6
-- name    : CarbonPricingTraffic.lemma_5_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:27:13.466507+00:00
-- url     : https://prove2.me/theorems/6f339696-05d8-510e-a774-58c3e88c10c2
-- title:
--   Lemma 5.6 — the market equilibrium prices of a tradable credit scheme form the interval [λ_low, λ_up]
-- statement:
--   Let $(B,g)$ be a feasible tradable credit scheme ($B\ge0$, charges $g\ge0$, some feasible flow with $G(x)\le B$) and let $\tau$ have a convex potential. Then $\underline\lambda=\min\{\lambda\ge0 \mid \exists x\in\mathrm{WE}(\lambda): G(x)\le B\}$ exists, and a price $\lambda\ge0$ is a market equilibrium price if and only if $\underline\lambda\le\lambda\le\bar\lambda$, where $\bar\lambda=\sup(\{\lambda\ge0\mid\exists x\in\mathrm{WE}(\lambda): G(x)\ge B\}\cup\{0\})\in[0,\infty]$.
--
--   Differences from the source:
--   - generalization: P_i is the set of simple s_i–t_i paths of a directed graph in which t_i is reachable from s_i → P_i is any finite nonempty type of paths per commodity (Inst); reason: Sections 3–4 use only the commodity/path structure; every network with t_i reachable from s_i is such an instance (PANetwork.toInst), so the statement specializes to the source
--   - generalization: edge charges g_e ≥ 0 with G(x) = Σ_e g_e x_e → a constant charge g0 (i,p) ≥ 0 per path; reason: the proof uses only constant path externalities; edge charges are the case g0 (i,p) = Σ_{e∈p} g_e
--   - encoding: λ̄ = sup(…) possibly +∞ → sSup in EReal of the coerced set, compared with (λ : EReal); reason: the supremum can be +∞ (B the minimal feasible budget); EReal represents it without a junk value
--   - encoding: Φ, Ψ_j : ℝ^P_{≥0} → ℝ differentiable with τ = ∇Φ, g_j = ∇Ψ_j on F → DifferentiableOn on Set.Ici 0 (derivatives within the orthant) and fderivWithin … (Pi.single a 1) = τ x a for x ∈ F (IsConvexPotential N.feasible); reason: derivatives on the closed orthant are within-derivatives, unique there (convex with nonempty interior); same instances
--   - encoding: functions F → ℝ^P (travel times, externalities), continuity on F → total functions Flow → Flow of which only the values on F are used; ContinuousOn … N.feasible; reason: Lean convention; values off F never enter any notion, so the instances are the same
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 5.6, p. 34

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **Lemma 5.6** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Lemma 5.6, p. 34). Let `(B, g)` be a feasible tradable credit scheme
and let `τ` have a convex potential. Then a price `λ ∈ ℝ_{≥0}` is a market equilibrium price iff
`λ ∈ [λ_low, λ_up]` with `λ_low = min {λ ∈ ℝ_{≥0} | ∃ x ∈ WE(λ) : G(x) ≤ B}` and
`λ_up = sup({λ ∈ ℝ_{≥0} | ∃ x ∈ WE(λ) : G(x) ≥ B} ∪ {0})`.

**Formalization Note.** The scheme charges a constant `g0 (i,p) ≥ 0` per unit of flow on path
`p` (the paper's edge charges `g_e ≥ 0` give `g0 (i,p) = ∑_{e ∈ p} g_e`), `B ≥ 0`, feasible: some
`x ∈ F` has `G(x) ≤ B`. The minimum `λ_low` is asserted to exist (`IsLeast`). The supremum
`λ_up` may be `+∞` and is taken in `EReal` (`λ ≤ λ_up` compares `(λ : EReal)`). Convex potential as
in Definition 4.1. -/
theorem lemma_5_6 (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip)
    (B : ℝ) (hB : 0 ≤ B) (hfeas : ∃ x ∈ N.feasible, N.G1 g0 x ≤ B) :
    ∃ tLow : ℝ, IsLeast {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE1 τ g0 t, N.G1 g0 x ≤ B} tLow ∧
      ∀ t : ℝ, 0 ≤ t →
        (N.IsMarketEqPrice τ g0 B t ↔
          tLow ≤ t ∧ (t : EReal) ≤
            sSup ((fun s : ℝ => (s : EReal)) ''
              {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WE1 τ g0 s, B ≤ N.G1 g0 x} ∪ {0})) := by sorry

end CarbonPricingTraffic
