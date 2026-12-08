-- Prove2me | Theorems.hex_5f.hex_3c.Thm_ShirokovInputDim_cmi_finite_rank
-- name    : ShirokovInputDim.cmi_finite_rank
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:22.997224+00:00
-- url     : https://prove2.me/theorems/5f3c235f-49ba-538c-8635-fa8acb9c96f7
-- title:
--   Finite-rank output CMI bound (p. 9) — $I(B:D|C)_{\Phi\otimes\mathrm{Id}_{CD}(\rho)}\le2\log\operatorname{rank}\rho_A$
-- statement:
--   Let $\Phi:A\to B$ be a channel, let $C,D$ be any systems (all separable), and let $\rho$ be a state of $ACD$ whose marginal $\rho_A=\operatorname{Tr}_{CD}\rho$ has finite rank. Then
--   $$I(B:D|C)_{\Phi\otimes\mathrm{Id}_{CD}(\rho)}\le2\log\operatorname{rank}\rho_A,$$
--   even when every marginal entropy of $\Phi\otimes\mathrm{Id}_{CD}(\rho)$ is infinite.
--
--   Differences from the source:
--   - encoding: separable (finite- or infinite-dimensional) Hilbert spaces H, states S(H), trace norm, completed tensor products, channels (CPTP maps T(H_A) → T(H_B)) → ℓ²(I) for a countable basis-label type I (product labels for tensor products), coefficient arrays, the published nuclear trace class, states and CPTP channels (Dependency50.P33, Frontier18.P01); reason: every separable Hilbert space has a countable orthonormal basis; the same objects and values; footnote 1's infinite-dimensional systems are included, finite ones as well
--   - generalization: systems A, B, C, D, E, … are assumed infinite-dimensional (footnote 1, p. 6: 'Here and in what follows'), except where the statement itself makes a system finite → every countable basis-label type, finite or infinite (finite-dimensional systems admitted); reason: the statement over all countable label types contains every infinite-dimensional instance, so it specializes to the source's statement; the finite-dimensional instances are true as well (a finite system embeds isometrically into an infinite one, and every quantity in the statement is unchanged by such an embedding)
--   - encoding: the bound 2 log rank ρ_A for finite-rank ρ_A → for every r with RankAtMost ρ_A r: I ≤ ofReal (2 log r); reason: at r = rank ρ_A this is the printed bound, and for r ≥ rank ρ_A it follows from it; equivalent
--   - encoding: the state ρ of H_ACD and the output state on BCD → registers A × (D × C), output B × (D × C), so that qcmi evaluates I(B:D|C); reason: a labelling of the tensor factors
--   - encoding: log of unspecified base → natural logarithm (Real.log), entropies in nats; reason: every term of every bound scales by the same factor under a change of base
-- source:
--   M. E. Shirokov, Continuity bounds for information characteristics of quantum channels depending on input dimension, arXiv:1604.00568v1, Finite-rank output CMI bound (p. 9), p. 9

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_fb.hex_f2.Def_QAlgorithms_Papers_Independent_Frontier18_P08
import Definitions.hex_19.hex_fb.Def_QAlgorithms_Papers_Independent_Renew46_P08

open scoped ENNReal

namespace ShirokovInputDim

open QAlgorithms.Papers.Independent.Dependency50.P33 (State tensorApply)
open QAlgorithms.Papers.Independent.Frontier18.P01 (Channel RankAtMost)
open QAlgorithms.Papers.Independent.Frontier18.P08 (partialTraceSecond)
open QAlgorithms.Papers.Independent.Renew46.P08 (qcmi)

/-- Finite-rank output CMI bound (arXiv:1604.00568v1, p. 9). Let `Φ : A → B` be a channel, `C, D`
any systems (all separable) and `ρ` a state of `ACD` (registers ordered `A × (D × C)`). If the
marginal `ρ_A = Tr_{CD} ρ` has finite rank, then
`I(B:D|C)_{Φ ⊗ Id_{CD}(ρ)} ≤ 2 log rank ρ_A`. The bound is stated for every `r ≥ rank ρ_A`
(`RankAtMost ρ_A r`), which at `r = rank ρ_A` is the printed bound. -/
theorem cmi_finite_rank {A B C D : Type} [Countable A] [Countable B] [Countable C]
    [Countable D] (Φ : Channel A B) (ρ : State (A × (D × C))) (r : ℕ)
    (hr : RankAtMost (partialTraceSecond ρ.coefficients) r) :
    qcmi (tensorApply Φ.val ρ.coefficients) ≤ ENNReal.ofReal (2 * Real.log r) := by sorry

end ShirokovInputDim
