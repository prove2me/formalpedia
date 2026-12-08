-- Prove2me | Theorems.hex_7b.hex_6e.Thm_SutterCapApprox_lemma_3_5
-- name    : SutterCapApprox.lemma_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:07.194522+00:00
-- url     : https://prove2.me/theorems/7b6e01df-e231-57e1-8b22-e080e756df3b
-- title:
--   Lemma 3.5: strong duality between (23) and (24)
-- statement:
--   Let $R\subseteq\mathbb R_{\ge0}$ be compact, $x\mapsto\rho_x$ a measurable map from $R$ to the density matrices on $\mathbb C^M$, $s\in L^\infty(R)$ satisfying Assumption 3.2, and $S$ a budget for which some density $p\in D(R)$ has $\langle p,s\rangle=S$. Strong duality holds between (23), $\sup\{H(\sigma)-\langle p,H(\rho)\rangle:\sigma=W^\star p,\langle p,s\rangle=S,p\in D(R),\sigma\in D(H)\}$, and (24), $\inf_{\lambda\in H^M}G(\lambda)+F(\lambda)$: the two optimal values are equal.
--
--   Differences from the source:
--   - encoding: optimal values of (23) (sup) and (24) (inf) → EReal supremum and EReal infimum over Hermitian λ; reason: finite under the hypotheses; no junk values
--   - encoding: G, G_ν of (24), (27) as suprema over densities with ⟨p, s⟩ = S → hypothesis that such a density exists; reason: only excludes budgets for which the printed objects are undefined
--   - encoding: s ∈ L∞(R) and Assumption 3.2 (operator K of type 𝒦 with s ≥ tr ρ_x K; s lower semicontinuous with compact sublevel sets) → s measurable, bounded on R and lower semicontinuous on R; reason: in finite dimension 3.2(i) holds with K = (inf_R s)·1 for bounded s; on compact R, sublevel sets of a lower semicontinuous s are compact
--   - encoding: a cq channel x ↦ ρ_x on R (W⋆p = ∫ ρ_x p(dx) presupposes measurability) → entrywise measurable ρ with density-matrix values on R; reason: needed for the integrals to be defined
--   - encoding: F(λ) = max_{σ ∈ D(H)} H(σ) − tr σλ (7) → its closed form log tr 2^{−λ} (9); reason: the equality is derived on p. 4 from Lemma 2.1
--   - encoding: dim H = M → hypothesis 1 ≤ M; reason: the paper's Hilbert space is nonzero
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Lemma 3.5, p. 12

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous
open Matrix MeasureTheory
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Lemma 3.5, arXiv:1407.8202v1, p. 12. Strong duality holds between (23) and (24): for the
continuous-input cq channel on a compact `R ⊆ ℝ_{≥0}`, the optimal value of (23) equals
`inf_{λ ∈ H^M} G(λ) + F(λ)` with `G` the continuous dual function (24). -/
theorem lemma_3_5 {M : ℕ} (hM : 1 ≤ M) (R : Set ℝ) (hRc : IsCompact R)
    (hR0 : R ⊆ Set.Ici 0)
    (ρ : ℝ → Matrix (Fin M) (Fin M) ℂ) (hρ : ∀ x ∈ R, SuperaddPerm.IsDensity (ρ x))
    (hρm : ∀ i j, Measurable fun x => ρ x i j)
    (s : ℝ → ℝ) (hsm : Measurable s) (hsb : ∃ C : ℝ, ∀ x ∈ R, |s x| ≤ C)
    (hs32 : LowerSemicontinuousOn s R)
    (S : ℝ) (hfeas : (feasC R s S).Nonempty) :
    prog23 ρ R s S = ⨅ (lam : Matrix (Fin M) (Fin M) ℂ) (_ : lam.IsHermitian),
      ((Fdual lam + Gcont ρ R s S lam : ℝ) : EReal) := by sorry

end SutterCapApprox
