-- Prove2me | Theorems.hex_55.hex_15.Thm_ShirokovInputDim_proposition_5
-- name    : ShirokovInputDim.proposition_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:21.906801+00:00
-- url     : https://prove2.me/theorems/5515e041-ff33-5205-9888-9b0085066a7e
-- title:
--   Proposition 5 — input-dimension continuity bounds (32)-(36) for $\bar C,C,Q,\bar C_p,C_p$, tightness of (32), (34), (35) and the diamond-norm variant
-- statement:
--   Let $\Phi,\Psi$ be channels from a finite-dimensional system $A$, with $d_A=\dim H_A$, to an arbitrary separable system $B$, which may be infinite-dimensional. The capacities are the expressions (26)-(31) (footnote 5). Let $\varepsilon$ be either $\beta(\Phi,\Psi)$ or $\|\Phi-\Psi\|_\diamond^{1/2}$, and let $g(\varepsilon)=(1+\varepsilon)h_2\big(\tfrac{\varepsilon}{1+\varepsilon}\big)$. For both choices of $\varepsilon$:
--
--   - **(32)** $\bar C(\Phi)$ and $\bar C(\Psi)$ are finite and
--   $$|\bar C(\Phi)-\bar C(\Psi)|\le\varepsilon\log d_A+\varepsilon\log2+2g(\varepsilon).$$
--   - **(33)** Every $\bar C(\Phi^{\otimes n})$ and $\bar C(\Psi^{\otimes n})$ is finite, the limits $C(\Phi)=\lim n^{-1}\bar C(\Phi^{\otimes n})$ and $C(\Psi)$ exist, and
--   $$|C(\Phi)-C(\Psi)|\le2\varepsilon\log d_A+2\varepsilon\log2+2g(\varepsilon).$$
--   - **(34)** The limits $Q(\Phi)=\lim n^{-1}\bar Q(\Phi^{\otimes n})$ and $Q(\Psi)$ exist, and
--   $$|Q(\Phi)-Q(\Psi)|\le2\varepsilon\log d_A+2\varepsilon\log2+2g(\varepsilon).$$
--   - **(35)** For all complementary channels $\hat\Phi$ of $\Phi$ and $\hat\Psi$ of $\Psi$,
--   $$|\bar C_p(\Phi)-\bar C_p(\Psi)|\le2\varepsilon\log d_A+2\varepsilon\log2+2g(\varepsilon).$$
--   - **(36)** For all complementary channels $\hat\Phi$ and $\hat\Psi$, the limits $C_p(\Phi)=\lim n^{-1}\bar C_p(\Phi^{\otimes n})$ and $C_p(\Psi)$ exist, and
--   $$|C_p(\Phi)-C_p(\Psi)|\le4\varepsilon\log d_A+4\varepsilon\log2+4g(\varepsilon).$$
--
--   **Tightness.** The bounds (32), (34) and (35) are tight: the coefficient of $\varepsilon\log d_A$ (1 in (32), 2 in (34) and (35)) cannot be lowered. For every smaller $c$ and every $\varepsilon_0>0$ there is $d_0$ such that for every $d\ge d_0$ there are channels $\Phi,\Psi$ from a $d$-dimensional system with $0<\beta(\Phi,\Psi)\le\varepsilon_0$ whose left-hand side is at least $c\,\beta(\Phi,\Psi)\log d$. For (34) these witnesses also come with the existence of the limits.
--
--   Differences from the source:
--   - encoding: separable (finite- or infinite-dimensional) Hilbert spaces H, states S(H), trace norm, completed tensor products, channels (CPTP maps T(H_A) → T(H_B)) → ℓ²(I) for a countable basis-label type I (product labels for tensor products), coefficient arrays, the published nuclear trace class, states and CPTP channels (Dependency50.P33, Frontier18.P01); reason: every separable Hilbert space has a countable orthonormal basis; the same objects and values; footnote 1's infinite-dimensional systems are included, finite ones as well
--   - encoding: β(Φ, Ψ) = inf ‖V_Φ − V_Ψ‖ over common Stinespring representations with an environment E (3) → bures Φ Ψ: infimum in [0, ∞] over every countable environment label type E and every pair of Stinespring isometries into ℓ²(B × E), operator norm; used through toReal; reason: the paper's environments are separable; the infimum is over a nonempty set (Stinespring's theorem) and is ≤ 2, so toReal is the printed number
--   - reading: ‖Φ − Ψ‖⋄ = sup over ρ ∈ T(H_AR), ‖ρ‖₁ = 1, of ‖(Φ − Ψ) ⊗ Id_R(ρ)‖₁ with R unspecified → diamondDist: the same supremum over trace-class X on ℓ²(A × A) with ‖X‖₁ = 1, i.e. R a copy of A; reason: the paper does not fix R; R ≅ A is the standard choice and already attains the diamond norm
--   - generalization: (33), (34), (36) state bounds on C, Q, C_p, the regularized limits (27), (29), (30) → each also concludes that both limits exist (Tendsto of n⁻¹C̄(Φ^{⊗n}), n⁻¹Q̄(Φ^{⊗n}), n⁻¹C̄_p(Φ^{⊗n})), and (33) that every C̄(Φ^{⊗n}), C̄(Ψ^{⊗n}) is finite; reason: the paper uses these limits as the capacities (footnote 5); they exist by superadditivity and the n log d_A bound, and stating it prevents a junk limit value; specializes to the printed bounds
--   - encoding: (32): |C̄(Φ) − C̄(Ψ)| for capacities with values in [0, ∞] → finiteness of C̄(Φ), C̄(Ψ) as conclusions, then the bound on toReal; reason: C̄ ≤ log d_A for finite A; the printed difference presupposes finite values
--   - reading: Q̄(Φ) = max_ρ I_c(Φ, ρ), I_c = H(Φ(ρ)) − H(Φ̂(ρ)) → Q̄ = real supremum over states of I(B:R)_{Φ⊗Id_R(ρ̂)} − H(ρ) (published finiteInputCoherentInfo, R ≅ A); reason: the paper's own representation (p. 15); it equals H(Φ(ρ)) − H(Φ̂(ρ)) whenever that is defined, and is finite for finite A; the maximum is attained (compact state space, continuity), so the supremum is the printed max
--   - encoding: C̄_p(Φ) = sup[χ_Φ − χ_Φ̂] for 'a' complementary channel Φ̂; C_p via (Φ^{⊗n})^  → (35), (36) for every pair of complementary channels Φc, Ψc (any separable environments); the complement of Φ^{⊗n} is Φc^{⊗n}; reason: χ_Φ̂ does not depend on the choice of complement (complements are related by partial isometries), and Φ̂^{⊗n} is a complement of Φ^{⊗n} (isometry V^{⊗n}); the universally quantified form is equivalent
--   - encoding: E(H_A): all ensembles of input states → all ℕ-labelled countable ensembles (zero weights allowed); reason: the paper's ensembles are finite or countable (p. 5)
--   - encoding: finite-dimensional A with d_A = dim H_A; arbitrary B → [Finite A], d_A = Nat.card A; [Countable B]; reason: the same systems
--   - reading: 'tight' ((32), (34), (35), with ε = β(Φ, Ψ) and d = d_A; not defined in the paper, which refers to [15]) → optimality of the coefficient 1 for (32), 2 for (34) and (35) of ε log d: for every c < 1 for (32), 2 for (34) and (35) and ε₀ > 0 there is d₀ such that for every d ≥ d₀ there are admissible data (systems, channels, states, chosen existentially) of the case with dimension parameter d and 0 < ε ≤ ε₀ whose left-hand side is ≥ c ε log d; reason: the planned reading of tightness (BRIEF pitfalls); the paper's witnesses (erasure channels, [15]'s examples) are of this form for large d_A
--   - encoding: log of unspecified base → natural logarithm (Real.log), entropies in nats; reason: every term of every bound scales by the same factor under a change of base
-- source:
--   M. E. Shirokov, Continuity bounds for information characteristics of quantum channels depending on input dimension, arXiv:1604.00568v1, Proposition 5, p. 15

import Mathlib
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_3d.hex_d2.Def_QAlgorithms_Papers_Independent_Claimed50_P39
import Definitions.hex_29.hex_16.Def_ShirokovInputDim_Systems
import Definitions.hex_d3.hex_a6.Def_ShirokovInputDim_Distances
import Definitions.hex_a6.hex_dd.Def_ShirokovInputDim_Capacities

open Filter
open scoped ENNReal Topology

namespace ShirokovInputDim

open QAlgorithms.Papers.Independent.Frontier18.P01 (Channel Complementary)
open QAlgorithms.Papers.Independent.Claimed50.P39 (g)

/-- Proposition 5 (arXiv:1604.00568v1, p. 15). Let `Φ, Ψ` be channels from a finite-dimensional
system `A` (`d_A = dim H_A`) to an arbitrary separable system `B` (possibly infinite-dimensional;
the capacities are the expressions (26)-(31), footnote 5). Let `ε = β(Φ, Ψ)` or
`ε = ‖Φ − Ψ‖⋄^{1/2}` and `g(ε) = (1 + ε) h₂(ε/(1 + ε))`. Then, for both choices of `ε`:
* (32) `C̄(Φ), C̄(Ψ)` are finite and `|C̄(Φ) − C̄(Ψ)| ≤ ε log d_A + ε log 2 + 2g(ε)`;
* (33) every `C̄(Φ^{⊗n}), C̄(Ψ^{⊗n})` is finite, the limits `C(Φ) = lim n⁻¹ C̄(Φ^{⊗n})` and
  `C(Ψ)` exist and `|C(Φ) − C(Ψ)| ≤ 2ε log d_A + 2ε log 2 + 2g(ε)`;
* (34) the limits `Q(Φ) = lim n⁻¹ Q̄(Φ^{⊗n})`, `Q(Ψ)` exist and
  `|Q(Φ) − Q(Ψ)| ≤ 2ε log d_A + 2ε log 2 + 2g(ε)`;
* (35) for all complementary channels `Φ̂` of `Φ` and `Ψ̂` of `Ψ`,
  `|C̄_p(Φ) − C̄_p(Ψ)| ≤ 2ε log d_A + 2ε log 2 + 2g(ε)`;
* (36) for all complementary channels `Φ̂`, `Ψ̂`, the limits `C_p(Φ) = lim n⁻¹ C̄_p(Φ^{⊗n})`,
  `C_p(Ψ)` exist and `|C_p(Φ) − C_p(Ψ)| ≤ 4ε log d_A + 4ε log 2 + 4g(ε)`.
The bounds (32), (34) and (35) are tight: the coefficient (1 for (32), 2 for (34) and (35)) of
`ε log d_A` cannot be lowered — for every smaller `c` and every `ε₀ > 0` there is `d₀` such that for
every `d ≥ d₀` there are channels `Φ, Ψ` from a `d`-dimensional `A` with
`0 < β(Φ, Ψ) ≤ ε₀` whose left-hand side is `≥ c β(Φ, Ψ) log d`. -/
theorem proposition_5 :
    (∀ {A B : Type} [Finite A] [Countable B] (Φ Ψ : Channel A B),
      ∀ ε ∈ ({(bures Φ Ψ).toReal, Real.sqrt (diamondDist Φ.val Ψ.val).toReal} : Set ℝ),
        let dA : ℝ := Nat.card A
        -- (32)
        (holevoCap Φ.val < ⊤ ∧ holevoCap Ψ.val < ⊤ ∧
          |(holevoCap Φ.val).toReal - (holevoCap Ψ.val).toReal| ≤
            ε * Real.log dA + ε * Real.log 2 + 2 * g ε) ∧
        -- (33)
        ((∀ n, holevoCap (tensorPow Φ.val n) < ⊤ ∧ holevoCap (tensorPow Ψ.val n) < ⊤) ∧
          Tendsto (fun n : ℕ => (holevoCap (tensorPow Φ.val n)).toReal / n) atTop
            (𝓝 (classicalCapacity Φ)) ∧
          Tendsto (fun n : ℕ => (holevoCap (tensorPow Ψ.val n)).toReal / n) atTop
            (𝓝 (classicalCapacity Ψ)) ∧
          |classicalCapacity Φ - classicalCapacity Ψ| ≤
            2 * ε * Real.log dA + 2 * ε * Real.log 2 + 2 * g ε) ∧
        -- (34)
        (Tendsto (fun n : ℕ => coherentCap (tensorPow Φ.val n) / n) atTop
            (𝓝 (quantumCapacity Φ)) ∧
          Tendsto (fun n : ℕ => coherentCap (tensorPow Ψ.val n) / n) atTop
            (𝓝 (quantumCapacity Ψ)) ∧
          |quantumCapacity Φ - quantumCapacity Ψ| ≤
            2 * ε * Real.log dA + 2 * ε * Real.log 2 + 2 * g ε) ∧
        -- (35)
        (∀ (E E' : Type) [Countable E] [Countable E'] (Φc : Channel A E) (Ψc : Channel A E'),
          Complementary Φ Φc → Complementary Ψ Ψc →
          |privateHolevoCap Φ.val Φc.val - privateHolevoCap Ψ.val Ψc.val| ≤
            2 * ε * Real.log dA + 2 * ε * Real.log 2 + 2 * g ε) ∧
        -- (36)
        (∀ (E E' : Type) [Countable E] [Countable E'] (Φc : Channel A E) (Ψc : Channel A E'),
          Complementary Φ Φc → Complementary Ψ Ψc →
          Tendsto (fun n : ℕ => privateHolevoCap (tensorPow Φ.val n) (tensorPow Φc.val n) / n)
            atTop (𝓝 (privateCapacity Φ Φc)) ∧
          Tendsto (fun n : ℕ => privateHolevoCap (tensorPow Ψ.val n) (tensorPow Ψc.val n) / n)
            atTop (𝓝 (privateCapacity Ψ Ψc)) ∧
          |privateCapacity Φ Φc - privateCapacity Ψ Ψc| ≤
            4 * ε * Real.log dA + 4 * ε * Real.log 2 + 4 * g ε)) ∧
    -- tightness of (32)
    (∀ c : ℝ, c < 1 → ∀ ε₀ : ℝ, 0 < ε₀ → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∃ (A B : Type) (_ : Finite A) (_ : Countable B) (Φ Ψ : Channel A B),
        Nat.card A = d ∧ 0 < (bures Φ Ψ).toReal ∧ (bures Φ Ψ).toReal ≤ ε₀ ∧
        c * (bures Φ Ψ).toReal * Real.log d ≤
          |(holevoCap Φ.val).toReal - (holevoCap Ψ.val).toReal|) ∧
    -- tightness of (34)
    (∀ c : ℝ, c < 2 → ∀ ε₀ : ℝ, 0 < ε₀ → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∃ (A B : Type) (_ : Finite A) (_ : Countable B) (Φ Ψ : Channel A B),
        Nat.card A = d ∧ 0 < (bures Φ Ψ).toReal ∧ (bures Φ Ψ).toReal ≤ ε₀ ∧
        Tendsto (fun n : ℕ => coherentCap (tensorPow Φ.val n) / n) atTop
          (𝓝 (quantumCapacity Φ)) ∧
        Tendsto (fun n : ℕ => coherentCap (tensorPow Ψ.val n) / n) atTop
          (𝓝 (quantumCapacity Ψ)) ∧
        c * (bures Φ Ψ).toReal * Real.log d ≤ |quantumCapacity Φ - quantumCapacity Ψ|) ∧
    -- tightness of (35)
    (∀ c : ℝ, c < 2 → ∀ ε₀ : ℝ, 0 < ε₀ → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∃ (A B E E' : Type) (_ : Finite A) (_ : Countable B) (_ : Countable E)
        (_ : Countable E') (Φ Ψ : Channel A B) (Φc : Channel A E) (Ψc : Channel A E'),
        Nat.card A = d ∧ Complementary Φ Φc ∧ Complementary Ψ Ψc ∧
        0 < (bures Φ Ψ).toReal ∧ (bures Φ Ψ).toReal ≤ ε₀ ∧
        c * (bures Φ Ψ).toReal * Real.log d ≤
          |privateHolevoCap Φ.val Φc.val - privateHolevoCap Ψ.val Ψc.val|) := by sorry

end ShirokovInputDim
