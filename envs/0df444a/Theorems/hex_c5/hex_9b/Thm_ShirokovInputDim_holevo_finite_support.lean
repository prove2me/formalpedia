-- Prove2me | Theorems.hex_c5.hex_9b.Thm_ShirokovInputDim_holevo_finite_support
-- name    : ShirokovInputDim.holevo_finite_support
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:24.44759+00:00
-- url     : https://prove2.me/theorems/c59b34b0-2ff3-5daf-ada3-96a3065871d8
-- title:
--   Finite input-support Holevo bound (p. 8) — $\chi_\Phi(\{p_i,\rho_i\})\le\log\dim H^0_A$
-- statement:
--   Let $\Phi:A\to B$ be a channel between separable systems, and let $\{p_i,\rho_i\}$ be a countable ensemble whose average state $\bar\rho$ is supported by a finite-dimensional subspace $H^0_A\subseteq H_A$. Then the output Holevo quantity $\chi_\Phi(\{p_i,\rho_i\})=\sum_ip_iH(\Phi(\rho_i)\,\|\,\Phi(\bar\rho))$ is finite and
--   $$\chi_\Phi(\{p_i,\rho_i\})\le\log\dim H^0_A,$$
--   even when the output entropies $H(\Phi(\rho_i))$ are infinite.
--
--   Differences from the source:
--   - encoding: separable (finite- or infinite-dimensional) Hilbert spaces H, states S(H), trace norm, completed tensor products, channels (CPTP maps T(H_A) → T(H_B)) → ℓ²(I) for a countable basis-label type I (product labels for tensor products), coefficient arrays, the published nuclear trace class, states and CPTP channels (Dependency50.P33, Frontier18.P01); reason: every separable Hilbert space has a countable orthonormal basis; the same objects and values; footnote 1's infinite-dimensional systems are included, finite ones as well
--   - generalization: systems A, B, C, D, E, … are assumed infinite-dimensional (footnote 1, p. 6: 'Here and in what follows'), except where the statement itself makes a system finite → every countable basis-label type, finite or infinite (finite-dimensional systems admitted); reason: the statement over all countable label types contains every infinite-dimensional instance, so it specializes to the source's statement; the finite-dimensional instances are true as well (a finite system embeds isometrically into an infinite one, and every quantity in the statement is unchanged by such an embedding)
--   - encoding: 'χ_Φ is finite and does not exceed log dim H⁰_A' → χ_Φ ≤ ENNReal.ofReal (log finrank H⁰_A) in [0, ∞]; reason: an [0, ∞]-valued bound by a finite number contains the finiteness claim
--   - encoding: log of unspecified base → natural logarithm (Real.log), entropies in nats; reason: every term of every bound scales by the same factor under a change of base
-- source:
--   M. E. Shirokov, Continuity bounds for information characteristics of quantum channels depending on input dimension, arXiv:1604.00568v1, Finite input-support Holevo bound (p. 8), p. 8

import Mathlib
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_19.hex_fb.Def_QAlgorithms_Papers_Independent_Renew46_P08
import Definitions.hex_13.hex_76.Def_QAlgorithms_Papers_Independent_Intakenext100_P02
import Definitions.hex_29.hex_16.Def_ShirokovInputDim_Systems

open scoped ENNReal

namespace ShirokovInputDim

open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Frontier18.P01 (Channel CountableStateEnsemble)
open QAlgorithms.Papers.Independent.Renew46.P08 (countableAverage)
open QAlgorithms.Papers.Independent.Intakenext100.P02 (countableOutputHolevo)

/-- Finite input-support Holevo bound (arXiv:1604.00568v1, p. 8). Let `Φ : A → B` be a channel
between separable systems and `{pᵢ, ρᵢ}` a countable ensemble whose average state `ρ̄` is
supported by a finite-dimensional subspace `H⁰_A ⊆ H_A`. Then the output Holevo quantity
`χ_Φ({pᵢ, ρᵢ}) = Σᵢ pᵢ H(Φ(ρᵢ) ‖ Φ(ρ̄))` is finite and does not exceed `log dim H⁰_A`. -/
theorem holevo_finite_support {A B : Type} [Countable A] [Countable B] (Φ : Channel A B)
    (e : CountableStateEnsemble A) (K : Submodule ℂ (Hilbert A)) [FiniteDimensional ℂ K]
    (hK : SupportedIn (countableAverage e) K) :
    countableOutputHolevo Φ.val e ≤ ENNReal.ofReal (Real.log (Module.finrank ℂ K)) := by sorry

end ShirokovInputDim
