-- Prove2me | Theorems.hex_56.hex_d0.Thm_SutterCapApprox_lemma_3_7
-- name    : SutterCapApprox.lemma_3_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:22.825546+00:00
-- url     : https://prove2.me/theorems/56d0edac-bef6-5d97-8dd8-b1e5d0f4dbac
-- title:
--   Lemma 3.7: under Assumption 3.6 the dual (24) has a minimizer in $\Lambda$
-- statement:
--   In Section 3's setting ($R\subseteq\mathbb R_{\ge0}$ compact, measurable $x\mapsto\rho_x$, $s\in L^\infty(R)$ with Assumption 3.2, a budget $S$ met by some density) and under Assumption 3.6, $\gamma:=\min_{x\in R}\min\operatorname{spec}\rho_x>0$: the dual program (24) is equivalent to $\min\{G(\lambda)+F(\lambda):\lambda\in\Lambda\}$ with $\Lambda=\{\lambda\in H^M:\|\lambda\|_F\le M\log(\gamma^{-1}\vee e)\}$, i.e. some $\lambda^\star\in\Lambda$ minimizes $F+G$ over all of $H^M$.
--
--   Differences from the source:
--   - encoding: '(24) is equivalent to min over Λ' → some λ⋆ ∈ Λ minimizes F + G over all of H^M; reason: content of the equivalence
--   - encoding: γ = min_{x ∈ R} min spec ρ_x → the infimum over x ∈ R; reason: equal to the minimum whenever the minimum exists; for merely measurable ρ only the infimum is defined
--   - encoding: G, G_ν of (24), (27) as suprema over densities with ⟨p, s⟩ = S → hypothesis that such a density exists; reason: only excludes budgets for which the printed objects are undefined
--   - encoding: s ∈ L∞(R) and Assumption 3.2 (operator K of type 𝒦 with s ≥ tr ρ_x K; s lower semicontinuous with compact sublevel sets) → s measurable, bounded on R and lower semicontinuous on R; reason: in finite dimension 3.2(i) holds with K = (inf_R s)·1 for bounded s; on compact R, sublevel sets of a lower semicontinuous s are compact
--   - encoding: a cq channel x ↦ ρ_x on R → entrywise measurable ρ with density-matrix values on R; reason: needed for the integrals to be defined
--   - encoding: F(λ) = max_{σ ∈ D(H)} H(σ) − tr σλ (7) → its closed form log tr 2^{−λ} (9); reason: the equality is derived on p. 4 from Lemma 2.1
--   - encoding: dim H = M → hypothesis 1 ≤ M; reason: the paper's Hilbert space is nonzero
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Lemma 3.7, p. 12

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

/-- Lemma 3.7, arXiv:1407.8202v1, p. 12. Under Assumption 3.6 (`γ = min_{x ∈ R} min spec ρ_x > 0`),
the dual program (24) is equivalent to `min {G(λ) + F(λ) : λ ∈ Λ}` with
`Λ = {λ ∈ H^M : ‖λ‖_F ≤ M log(γ⁻¹ ∨ e)}`: some `λ⋆ ∈ Λ` minimizes `F + G` over all of `H^M`. -/
theorem lemma_3_7 {M : ℕ} (hM : 1 ≤ M) (R : Set ℝ) (hRc : IsCompact R)
    (hR0 : R ⊆ Set.Ici 0)
    (ρ : ℝ → Matrix (Fin M) (Fin M) ℂ) (hρ : ∀ x ∈ R, SuperaddPerm.IsDensity (ρ x))
    (hρm : ∀ i j, Measurable fun x => ρ x i j)
    (hγ : 0 < gammaR ρ R)
    (s : ℝ → ℝ) (hsm : Measurable s) (hsb : ∃ C : ℝ, ∀ x ∈ R, |s x| ≤ C)
    (hs32 : LowerSemicontinuousOn s R)
    (S : ℝ) (hfeas : (feasC R s S).Nonempty) :
    ∃ lamStar ∈ LamBall M (lamRadius M (gammaR ρ R)),
      ∀ lam : Matrix (Fin M) (Fin M) ℂ, lam.IsHermitian →
        Fdual lamStar + Gcont ρ R s S lamStar ≤
          Fdual lam + Gcont ρ R s S lam := by sorry

end SutterCapApprox
