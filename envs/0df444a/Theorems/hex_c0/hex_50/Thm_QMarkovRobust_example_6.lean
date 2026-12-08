-- Prove2me | Theorems.hex_c0.hex_50.Thm_QMarkovRobust_example_6
-- name    : QMarkovRobust.example_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:39.955281+00:00
-- url     : https://prove2.me/theorems/c0502012-00d5-5719-baa8-353f0f18d4b4
-- title:
--   Example 6 (corrected: ratio $=\log(1/x)+O(1)$) — $\Delta(\psi(x))/I(A:C|B)\to+\infty$ on a three-qubit family
-- statement:
--   For the three-qubit pure states $|\psi(x)\rangle=\frac1{\sqrt2}(|\phi_x\rangle|0\rangle|\phi_x\rangle+|\phi_{-x}\rangle|1\rangle|\phi_{-x}\rangle)$ with $|\phi_x\rangle=\sqrt{1-x^2}|0\rangle+x|1\rangle$ (Eq. (66)), and $y^2=1-x^2$:
--
--   - **(a)** For $0<x<1$: $\rho_A=\rho_C=\mathrm{diag}(y^2,x^2)$ and $\rho_B=\tfrac12\begin{pmatrix}1&(y^2-x^2)^2\\(y^2-x^2)^2&1\end{pmatrix}$ (Eqs. (67)-(68)).
--   - **(b)** For $0<x<1$: $S(\rho_A)=S(\rho_C)=-y^2\log y^2-x^2\log x^2$ (Eq. (69)), $S(\rho_B)=-(y^4+x^4)\log(y^4+x^4)-2x^2y^2\log(2x^2y^2)$ (Eq. (70)), and $I(A:C|B)_{\psi(x)}=2S(\rho_A)-S(\rho_B)$.
--   - **(c)** For all sufficiently small $x>0$: $I(A:C|B)_{\psi(x)}>0$ and $\Delta(\psi(x))/I(A:C|B)_{\psi(x)}\ge S(\rho_A)/(2S(\rho_A)-S(\rho_B))$ (Eq. (74)).
--   - **(d)** $S(\rho_A)/(2S(\rho_A)-S(\rho_B))=\log(1/x)+O(1)$ as $x\to0^+$.
--   - **(e)** $\Delta(\psi(x))/I(A:C|B)_{\psi(x)}\to+\infty$ as $x\to0^+$.
--
--   All logarithms are binary.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces A, B, C (p. 4) → finite index types A, B, C : Type; operators on A ⊗ B ⊗ C are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^n for a finite index set; register order A, B, C fixed for the mission
--   - encoding: S(ρ) = −Tr ρ log ρ with log the binary logarithm (p. 1) → vnEntropy ρ = −Re Tr(ρ · cfc (Real.logb 2) ρ); Real.logb 2 0 = 0 gives 0 log 0 = 0; reason: the trace is real on Hermitian operators; same value on every state
--   - encoding: infimum over Markov states µ on all finite-dimensional extensions Â ⊇ A, B̂ ⊇ B, Ĉ ⊇ C, ρ carried along the embeddings (Eq. (25), p. 5) → Delta ρ = ⨅ over a b c : ℕ, isometries V_A : A → ℂ^a, V_B : B → ℂ^b, V_C : C → ℂ^c and Markov µ on Fin a × Fin b × Fin c of relEnt ((V_A ⊗ V_B ⊗ V_C) ρ (V_A ⊗ V_B ⊗ V_C)†) µ, in EReal; reason: every finite-dimensional extension with its isometric embedding is unitarily equivalent to some ℂ^n with an isometry, and D is unitarily invariant; dimensions are unbounded as in the paper
--   - encoding: a pure state ψ_ABC → a unit vector ψ (star ψ ⬝ᵥ ψ = 1) and its density matrix pureState ψ = |ψ⟩⟨ψ|; Δ(ψ) means Delta (pureState ψ); reason: standard identification of pure states with unit vectors
--   - correction: Eq. (74): S(ρ_A)/(2S(ρ_A) − S(ρ_B)) = −ln 2/ln x + O(1) as x → 0 → S(ρ_A)/(2S(ρ_A) − S(ρ_B)) − log₂(1/x) = O(1) as x → 0⁺; reason: by (72)-(73) on p. 12, S(ρ_A) = −2x² ln x/ln 2 + x²/ln 2 + O(x⁴) and 2S(ρ_A) − S(ρ_B) = 2x² + o(x²), so the ratio is −ln x/ln 2 + 1/(2 ln 2) + o(1); the printed −ln 2/ln x tends to 0, contradicting the next sentence ('approach +∞'): the fraction is inverted. Numerically the difference is 0.712 at x = 0.01 and 0.721 at x = 0.001 (→ 1/(2 ln 2))
--   - reading: x 'a real parameter' (p. 11); (72)-(74) use 0 < x < 1 → clauses (a)-(b) for x ∈ (0, 1); clauses (c)-(e) as x → 0⁺ (nhdsWithin 0 (Ioi 0)); reason: the paper's computation assumes 0 < x < 1 (p. 12) and the limit is x → 0
--   - reading: O(1) as x → 0 → IsBigO (𝓝[>] 0) of the difference against the constant 1; reason: bounded on some interval (0, δ)
--   - reading: the inequality (74) Δ(ρ)/I ≥ ratio 'as x → 0', with Δ(ρ) meaning Δ(ψ(x)) → ∀ᶠ x in 𝓝[>] 0, 0 < I ∧ ratio · I ≤ Δ(ψ(x)); reason: the inequality is stated for small x; positivity of I is stated so that the quotient is defined
--   - encoding: Δ/I ≥ ratio → ratio · I ≤ Δ in EReal together with I > 0; reason: equivalent for I > 0; avoids dividing an extended real
--   - encoding: Δ/I approaches +∞ as x decreases → ∀ M : ℝ, ∀ᶠ x in 𝓝[>] 0, M · I ≤ Δ(ψ(x)); reason: with I > 0 eventually (clause (c)) this is Δ/I → +∞, without division or a junk value
--   - encoding: y = √(1 − x²), y² − x² → 1 − x², 1 − x² − x², (1 − x²)² + x⁴, 2x²(1 − x²); reason: y² = 1 − x² substituted
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Example 6, p. 11

import Mathlib
import Definitions.hex_2d.hex_9e.Def_QMarkovRobust_Delta
import Definitions.hex_e2.hex_8e.Def_QMarkovRobust_Examples

open Filter Topology Asymptotics

namespace QMarkovRobust

/-- Ibinson, Linden, Winter, arXiv:quant-ph/0611057v1, Example 6 (PDF pp. 11-12), Eqs. (66)-(74),
with the asymptotics of (74) corrected. For the three-qubit pure states `ψ(x)` of Eq. (66), with
`y² = 1 − x²`:
(a) for `0 < x < 1`, `ρ_A = ρ_C = diag(y², x²)` and `ρ_B = ½ [[1, (y² − x²)²], [(y² − x²)², 1]]`
  (Eqs. (67)-(68));
(b) for `0 < x < 1`, `S(ρ_A) = S(ρ_C) = −y² log y² − x² log x²` (Eq. (69)),
  `S(ρ_B) = −(y⁴ + x⁴) log(y⁴ + x⁴) − 2x²y² log(2x²y²)` (Eq. (70)), and
  `I(A:C|B)_{ψ(x)} = 2 S(ρ_A) − S(ρ_B)`;
(c) for all small `x > 0`, `I(A:C|B)_{ψ(x)} > 0` and
  `Δ(ψ(x)) / I(A:C|B)_{ψ(x)} ≥ S(ρ_A) / (2 S(ρ_A) − S(ρ_B))` (Eq. (74));
(d) `S(ρ_A) / (2 S(ρ_A) − S(ρ_B)) = log(1/x) + O(1)` as `x → 0⁺` (corrected from the printed
  `−ln 2 / ln x + O(1)`);
(e) `Δ(ψ(x)) / I(A:C|B)_{ψ(x)} → +∞` as `x → 0⁺`: for every `M`, eventually
  `Δ(ψ(x)) ≥ M · I(A:C|B)_{ψ(x)}`. Bits throughout. -/
theorem example_6 :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      margA (pureState (psiEx6 x)) = !![((1 - x ^ 2 : ℝ) : ℂ), 0; 0, ((x ^ 2 : ℝ) : ℂ)] ∧
      margC (pureState (psiEx6 x)) = !![((1 - x ^ 2 : ℝ) : ℂ), 0; 0, ((x ^ 2 : ℝ) : ℂ)] ∧
      margB (pureState (psiEx6 x)) =
        (1 / 2 : ℂ) • !![1, (((1 - x ^ 2 - x ^ 2) ^ 2 : ℝ) : ℂ);
          (((1 - x ^ 2 - x ^ 2) ^ 2 : ℝ) : ℂ), 1]) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      vnEntropy (margA (pureState (psiEx6 x))) =
        -(1 - x ^ 2) * Real.logb 2 (1 - x ^ 2) - x ^ 2 * Real.logb 2 (x ^ 2) ∧
      vnEntropy (margC (pureState (psiEx6 x))) =
        -(1 - x ^ 2) * Real.logb 2 (1 - x ^ 2) - x ^ 2 * Real.logb 2 (x ^ 2) ∧
      vnEntropy (margB (pureState (psiEx6 x))) =
        -((1 - x ^ 2) ^ 2 + x ^ 4) * Real.logb 2 ((1 - x ^ 2) ^ 2 + x ^ 4) -
          2 * x ^ 2 * (1 - x ^ 2) * Real.logb 2 (2 * x ^ 2 * (1 - x ^ 2)) ∧
      cmi (pureState (psiEx6 x)) =
        2 * vnEntropy (margA (pureState (psiEx6 x))) - vnEntropy (margB (pureState (psiEx6 x)))) ∧
    (∀ᶠ x in 𝓝[>] (0 : ℝ),
      0 < cmi (pureState (psiEx6 x)) ∧
      ((vnEntropy (margA (pureState (psiEx6 x))) /
          (2 * vnEntropy (margA (pureState (psiEx6 x))) - vnEntropy (margB (pureState (psiEx6 x))))
          * cmi (pureState (psiEx6 x)) : ℝ) : EReal) ≤ Delta (pureState (psiEx6 x))) ∧
    ((fun x : ℝ => vnEntropy (margA (pureState (psiEx6 x))) /
          (2 * vnEntropy (margA (pureState (psiEx6 x))) - vnEntropy (margB (pureState (psiEx6 x))))
        - Real.logb 2 (1 / x)) =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ))) ∧
    (∀ M : ℝ, ∀ᶠ x in 𝓝[>] (0 : ℝ),
      ((M * cmi (pureState (psiEx6 x)) : ℝ) : EReal) ≤ Delta (pureState (psiEx6 x))) := by sorry

end QMarkovRobust
