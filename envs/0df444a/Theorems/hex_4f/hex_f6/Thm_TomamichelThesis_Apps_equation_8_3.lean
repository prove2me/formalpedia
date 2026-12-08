-- Prove2me | Theorems.hex_4f.hex_f6.Thm_TomamichelThesis_Apps_equation_8_3
-- name    : TomamichelThesis.Apps.equation_8_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:27:06.689682+00:00
-- url     : https://prove2.me/theorems/4ff6524e-5b4c-5fd1-85db-9b65989bfdb1
-- title:
--   Equation (8.3) — per-round sandwich: (1/n) H^{√(2ε−ε²)}_max(Zⁿ|Bⁿ) ≤ m̄^ε(Z|B) ≤ (1/n)(H^{ε/2}_max(Zⁿ|Bⁿ) + 2 log(1/ε) + 6) (corrected: Def. 5.2's inner H^ε read as H)
-- statement:
--   Let $\rho_{ZB}$ be a state on $\mathcal H_Z\otimes\mathcal H_B$ classical on $Z$ (as in (8.1)), $0<\varepsilon<1$ and $n\ge1$. The minimal message length per round $\bar m^\varepsilon(Z|B)_\rho=\frac1nm^\varepsilon(Z^n|B^n)_\rho$ for $\rho_{Z^nB^n}=\rho_{ZB}^{\otimes n}$ satisfies
--   $$\frac1nH^{\sqrt{2\varepsilon-\varepsilon^2}}_{\max}(Z^n|B^n)_\rho\le\bar m^\varepsilon(Z|B)_\rho\le\frac1n\Big(H^{\varepsilon/2}_{\max}(Z^n|B^n)_\rho+2\log\frac1\varepsilon+6\Big).$$
--
--   Differences from the source:
--   - correction: Definition 5.2 (p. 74) prints H^ε_min(A|B)_ρ := max_ρ̃ H^ε_min(A|B)_ρ̃ and H^ε_max(A|B)_ρ := min_ρ̃ H^ε_max(A|B)_ρ̃ (the smooth entropy inside its own definition) → smoothCondMin ε ρ = sSup (condMin '' ball ρ ε) and smoothCondMax ε ρ = sInf (condMax '' ball ρ ε) (non-smooth H_min, H_max inside); reason: typo: the printed definition is circular; the text right after it (p. 74, PDF 80) says there is ρ̃ ∈ B^ε(ρ_AB) with H^ε_min(A|B)_ρ = H_min(A|B)_ρ̃ and that H^0_min(A|B)_ρ = H_min(A|B)_ρ, which fixes the non-smooth entropy inside (series-wide repair, CAPTAIN_BRIEF hard rule 7)
--   - reading: ρ_ZB ∈ S≤(H_ZB) classical on Z → IsNormalized ρ (tr ρ = 1) and IsClassicalOn ρ; reason: the setting (8.1) on p. 128 fixes P_Z a probability distribution and ρ^z_B ∈ S=(H_B), and p_err is defined with Σ_z P(z) = 1; for strictly sub-normalized ρ_ZB with 1 − tr ρ > ε every protocol has p_err ≥ 1 − tr ρ > ε, so m^ε = +∞ and the direct bound fails (DISPROOF.md)
--   - encoding: block length n → n : ℕ with 1 ≤ n; reason: a block length is a positive integer; excludes only the undefined 1/0
--   - encoding: finite-dimensional Hilbert spaces H_Z, H_B, H_E, H_M, H_S; operators, P(H), S=(H), S≤(H) → Matrix ι ι ℂ over finite index types (bipartite systems as product index types z × b); P(H) = PosSemidef; S=(H) = IsNormalized (PSD, trace 1); S≤(H) = IsSubnormalized (PSD, 0 < tr ≤ 1); reason: Lean convention for finite-dimensional systems; same instances
--   - encoding: min-, max- and smooth entropies with values in [−∞, +∞], binary log → EReal-valued condMin, condMax, smoothCondMin, smoothCondMax with Real.logb 2 and log₂ 0 = ⊥; reason: Lean convention for extended-real values; for the states of the theorem the entropies are finite, so no instance changes
--   - encoding: generalized fidelity as the supremum over embeddings (Definition 3.2) → genFidelity ρ τ = ‖√ρ√τ‖₁ + √((1 − tr ρ)(1 − tr τ)), the closed form of Lemma 3.1; reason: Lemma 3.1 (p. 49) shows the two agree on S≤(H); every use is on S≤ arguments
--   - encoding: max (min) over the compact ε-ball in Definition 5.2 → sSup (sInf) over the ball in EReal; reason: the extrema are attained (compactness, p. 74), so max = sup and min = inf
--   - encoding: ρ_ZB classical on Z, ρ_ZB = Σ_z P_Z(z)|z⟩⟨z| ⊗ ρ^z_B (8.1) → IsClassicalOn ρ (block diagonal in the standard basis of H_Z), with P_Z(z)ρ^z_B = blockOf ρ z; reason: every block-diagonal state has the form (8.1) (P_Z(z) = tr of the block, ρ^z_B its normalization, arbitrary when P_Z(z) = 0) and conversely; same instances
--   - encoding: protocol P = {e, D} with message register M of dimension d_M, m^ε = min{log d_M : p_err ≤ ε} → msgLen ε ρ = sInf in EReal of log₂ d over d : ℕ, encoders e : Z → Fin d and POVMs D : Z → Matrix (b × Fin d) with errProb ≤ ε; reason: M ≅ ℂ^d; the set of values log₂ d is discrete and nonempty (d = |Z| with perfect decoding), so the infimum is the attained minimum
--   - encoding: ρ_{ZⁿBⁿ} = ρ_ZB^{⊗n} as a state on Zⁿ Bⁿ → jointPow ρ n on (Fin n → z) × (Fin n → b), entries ∏ᵢ ρ_{(xᵢ,yᵢ),(x′ᵢ,y′ᵢ)}; reason: the regrouped tensor power; same operator
-- source:
--   arXiv:1203.2142v2, Equation (8.3), p. 129

import Mathlib
import Definitions.hex_8c.hex_79.Def_TomamichelThesis_Apps_Basic
import Definitions.hex_04.hex_9c.Def_TomamichelThesis_Apps_Protocols

set_option autoImplicit false

open Matrix ComplexOrder Filter

namespace TomamichelThesis.Apps

/-- **Equation (8.3)** (Tomamichel, arXiv:1203.2142v2, p. 129, PDF 135). Let `ρ_ZB` be a state
classical on `Z` (as in (8.1)), `0 < ε < 1` and `n ≥ 1`. The minimal message length per round
`m̄^ε(Z|B)_ρ = (1/n) m^ε(Zⁿ|Bⁿ)_ρ` for `ρ_{ZⁿBⁿ} = ρ_ZB^{⊗n}` satisfies
`(1/n) H^{√(2ε−ε²)}_max(Zⁿ|Bⁿ)_ρ ≤ m̄^ε(Z|B)_ρ ≤ (1/n)(H^{ε/2}_max(Zⁿ|Bⁿ)_ρ + 2 log(1/ε) + 6)`. -/
theorem equation_8_3 {z b : Type} [Fintype z] [DecidableEq z] [Fintype b] [DecidableEq b]
    (ρ : Matrix (z × b) (z × b) ℂ) (hρ : IsNormalized ρ) (hcl : IsClassicalOn ρ)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) (hn : 1 ≤ n) :
    ((1 / (n : ℝ) : ℝ) : EReal) * smoothCondMax (Real.sqrt (2 * ε - ε ^ 2)) (jointPow ρ n) ≤
        perRoundMsgLen ε ρ n ∧
    perRoundMsgLen ε ρ n ≤ ((1 / (n : ℝ) : ℝ) : EReal) *
        (smoothCondMax (ε / 2) (jointPow ρ n) +
          ((2 * Real.logb 2 (1 / ε) + 6 : ℝ) : EReal)) := by sorry

end TomamichelThesis.Apps
