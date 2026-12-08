-- Prove2me | Theorems.hex_c5.hex_a5.Thm_ShirokovInputDim_remark_1
-- name    : ShirokovInputDim.remark_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:57.0595+00:00
-- url     : https://prove2.me/theorems/c5a5bf91-6aa4-57f4-9c51-f46408f3ebe9
-- title:
--   Remark 1 — in Proposition 4 one can take $d_A=\dim H_A$ when $\dim H_A<+\infty$
-- statement:
--   Let $\Phi,\Psi:A\to B$ be channels with $A$ finite-dimensional, and let $B,C,D$ be separable systems. Let $n\ge1$ and let $\rho$ be any state of $H_A^{\otimes n}\otimes H_{CD}$. Let $\varepsilon$ be either $\beta(\Phi,\Psi)$ or $\|\Phi-\Psi\|_\diamond^{1/2}$. Then both values $I(B^n:D|C)$ below are finite and
--   $$|I(B^n:D|C)_{\Phi^{\otimes n}\otimes\mathrm{Id}_{CD}(\rho)}-I(B^n:D|C)_{\Psi^{\otimes n}\otimes\mathrm{Id}_{CD}(\rho)}|\le2n(\varepsilon\log(2\dim H_A)+g(\varepsilon)).$$
--   This is the bound of Proposition 4 with $d_A=\dim H_A$.
--
--   Differences from the source:
--   - encoding: separable (finite- or infinite-dimensional) Hilbert spaces H, states S(H), trace norm, completed tensor products, channels (CPTP maps T(H_A) → T(H_B)) → ℓ²(I) for a countable basis-label type I (product labels for tensor products), coefficient arrays, the published nuclear trace class, states and CPTP channels (Dependency50.P33, Frontier18.P01); reason: every separable Hilbert space has a countable orthonormal basis; the same objects and values; footnote 1's infinite-dimensional systems are included, finite ones as well
--   - generalization: systems A, B, C, D, E, … are assumed infinite-dimensional (footnote 1, p. 6: 'Here and in what follows'), except where the statement itself makes a system finite → every countable basis-label type, finite or infinite (finite-dimensional systems admitted); reason: the statement over all countable label types contains every infinite-dimensional instance, so it specializes to the source's statement; the finite-dimensional instances are true as well (a finite system embeds isometrically into an infinite one, and every quantity in the statement is unchanged by such an embedding)
--   - encoding: β(Φ, Ψ) = inf ‖V_Φ − V_Ψ‖ over common Stinespring representations with an environment E (3) → bures Φ Ψ: infimum in [0, ∞] over every countable environment label type E and every pair of Stinespring isometries into ℓ²(B × E), operator norm; used through toReal; reason: the paper's environments are separable; the infimum is over a nonempty set (Stinespring's theorem) and is ≤ 2, so toReal is the printed number
--   - reading: ‖Φ − Ψ‖⋄ = sup over ρ ∈ T(H_AR), ‖ρ‖₁ = 1, of ‖(Φ − Ψ) ⊗ Id_R(ρ)‖₁ with R unspecified → diamondDist: the same supremum over trace-class X on ℓ²(A × A) with ‖X‖₁ = 1, i.e. R a copy of A; reason: the paper does not fix R; R ≅ A is the standard choice and already attains the diamond norm
--   - reading: 'one can take d_A ≐ dim H_A' (in Proposition 4) → Proposition 4's bound, in both its β and its ‖Φ − Ψ‖⋄^{1/2} form, with d_A = Nat.card A, for every state ρ, with both values finite; reason: Remark 1 qualifies Proposition 4, whose diamond-norm variant is part of the proposition; for finite A every ρ_{A_k} has finite rank ≤ dim H_A
--   - encoding: n ∈ ℕ, the state ρ ∈ S(H_A^{⊗n} ⊗ H_CD) → 1 ≤ n, registers (Fin n → A) × (D × C), Φ^{⊗n} as tensorPow; reason: the paper's ℕ starts at 1 (d_A^{1/n}); a labelling of the factors
--   - encoding: log of unspecified base → natural logarithm (Real.log), entropies in nats; reason: every term of every bound scales by the same factor under a change of base
-- source:
--   M. E. Shirokov, Continuity bounds for information characteristics of quantum channels depending on input dimension, arXiv:1604.00568v1, Remark 1, p. 11

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_3d.hex_d2.Def_QAlgorithms_Papers_Independent_Claimed50_P39
import Definitions.hex_19.hex_fb.Def_QAlgorithms_Papers_Independent_Renew46_P08
import Definitions.hex_29.hex_16.Def_ShirokovInputDim_Systems
import Definitions.hex_d3.hex_a6.Def_ShirokovInputDim_Distances

open scoped ENNReal

namespace ShirokovInputDim

open QAlgorithms.Papers.Independent.Dependency50.P33 (State tensorApply)
open QAlgorithms.Papers.Independent.Frontier18.P01 (Channel)
open QAlgorithms.Papers.Independent.Claimed50.P39 (g)
open QAlgorithms.Papers.Independent.Renew46.P08 (qcmi)

/-- Remark 1 (arXiv:1604.00568v1, p. 11): in Proposition 4 one can take `d_A = dim H_A` when
`dim H_A < +∞`. For channels `Φ, Ψ : A → B` with `A` finite-dimensional, any separable `B, C, D`,
`n ≥ 1` and every state `ρ` of `A^n CD` (registers `(Fin n → A) × (D × C)`), both values of
`I(Bⁿ:D|C)` are finite and
`|I(Bⁿ:D|C)_{Φ^{⊗n} ⊗ Id_{CD}(ρ)} − I(Bⁿ:D|C)_{Ψ^{⊗n} ⊗ Id_{CD}(ρ)}| ≤ 2n(ε log(2 dim H_A) + g(ε))`
for `ε = β(Φ, Ψ)` and also for `ε = ‖Φ − Ψ‖⋄^{1/2}` (the diamond-norm variant of Proposition 4). -/
theorem remark_1 {A B C D : Type} [Finite A] [Countable B] [Countable C] [Countable D]
    (n : ℕ) (hn : 1 ≤ n) (Φ Ψ : Channel A B) (ρ : State ((Fin n → A) × (D × C))) :
    ∀ ε ∈ ({(bures Φ Ψ).toReal, Real.sqrt (diamondDist Φ.val Ψ.val).toReal} : Set ℝ),
      qcmi (tensorApply (tensorPow Φ.val n) ρ.coefficients) < ⊤ ∧
      qcmi (tensorApply (tensorPow Ψ.val n) ρ.coefficients) < ⊤ ∧
      |(qcmi (tensorApply (tensorPow Φ.val n) ρ.coefficients)).toReal -
          (qcmi (tensorApply (tensorPow Ψ.val n) ρ.coefficients)).toReal| ≤
        2 * n * (ε * Real.log (2 * Nat.card A) + g ε) := by sorry

end ShirokovInputDim
