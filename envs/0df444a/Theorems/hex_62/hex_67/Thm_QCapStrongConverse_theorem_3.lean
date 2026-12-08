-- Prove2me | Theorems.hex_62.hex_67.Thm_QCapStrongConverse_theorem_3
-- name    : QCapStrongConverse.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:26.743743+00:00
-- url     : https://prove2.me/theorems/6267b8fc-f60e-5a48-bab0-29f684dc5d7c
-- title:
--   Theorem 3 — integral representations of $Q^{(1)}_\alpha$ and $C^{(1)}_\alpha$ through tilted states
-- statement:
--   For every finite-dimensional channel $\mathcal M$ (Stinespring isometry $U:A\to B\otimes E$) and every $\alpha>1$, with $s_\alpha=(\alpha-1)/\alpha$:
--   $$Q^{(1)}_\alpha(\mathcal M)=\sup_{\rho_A}\Big\{\frac1{s_\alpha}\int_0^{s_\alpha}\big[H(B)_{\zeta(u)}-H(E)_{\zeta(u)}\big]du\Big\},\qquad(15)$$
--   $$C^{(1)}_\alpha(\mathcal M)=\sup_{\{\rho^x_A\}_x}\Big\{\frac1{s_\alpha}\int_0^{s_\alpha}I(X:B)_{\xi(u)}\,du\Big\}.\qquad(16)$$
--   Here $\zeta(u)$ is the quantum tilted state (35) at $u$ of the Stinespring output $U\rho_AU^\dagger$ (with $B$, $E$ restricted to the supports of the marginals when these are singular, p. 14); the second supremum is over finite families of pure input states, and $\xi(u)$ is the c-q tilted state (56) of the family $\omega^x_{BE}=U\psi^xU^\dagger$, the probability distribution being optimized separately at each $u$ (any saddle data of Lemma 9 at $u$). In Lean: (15) with every integrand interval integrable on $[0,s_\alpha]$; for (16), a selection $u\mapsto$ saddle data exists, and for every such selection (16) holds with interval-integrable integrands.
--
--   Differences from the source:
--   - encoding: a finite-dimensional quantum channel $\mathcal N:A\to B$ → a Stinespring isometry `U : Matrix (B × E) A ℂ` with `Uᴴ * U = 1`, $\mathcal N=\mathrm{Tr}_E(U\cdot U^\dagger)$, $\mathcal N^{\otimes n}$ given by the product isometry `tensorPow U n`; reason: every finite-dimensional channel has a Stinespring dilation, so quantifying over finite E and isometries U is quantifying over every channel; the paper fixes such a dilation (pp. 5-6)
--   - encoding: infima over density operators $\sigma_B$ in (4), (11), (30) → infima over positive definite density operators $\sigma_B$ (`IsPosDefDensity`), on which $\tilde D_\alpha$ is finite; reason: same value: $\tilde D_\alpha(\rho\|\sigma)=+\infty$ unless $\mathrm{supp}\,\rho\subseteq\mathrm{supp}\,\sigma$, and $\sigma_\varepsilon=(1-\varepsilon)\sigma+\varepsilon I/d\ge(1-\varepsilon)\sigma$ gives $\tilde D_\alpha(\rho\|\sigma_\varepsilon)\le\tilde D_\alpha(\rho\|\sigma)-\log(1-\varepsilon)$
--   - reading: $\zeta(u)$ for inputs whose output marginals are singular → `tiltedState`: the tilted state (35) built from optimizers positive on $\mathrm{supp}\,\omega_B$ (and any maximizing $\tau_E$), defined for every input; reason: the proof of Theorem 3 (p. 14) restricts $B$ and $E$ to the supports; no faithfulness hypothesis on $\rho_A$ is added
--   - encoding: 'finite families of pure input states', 'the distribution optimized separately at each $u$' → `PureFamily A` ($k\ge1$ unit vectors) and a selection `sel F u` of saddle data at each $u\in(0,s_\alpha)$, quantified universally; reason: the identity holds for every selection (p. 14: choices on a null set do not affect the integral)
--   - generalization: the identities (15), (16) → the identities together with interval integrability of every integrand and the existence of a saddle-data selection; reason: Lean's interval integral of a non-integrable function is $0$ and a universally quantified selection would be vacuous if none existed; both added facts are true (Lemma 7 gives a $C^1$ integrand, Lemma 10 an a.e. derivative of a Lipschitz function, Lemma 9 the saddle pairs), and dropping them gives the paper's statement
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Theorem 3, p. 5, Eqs. (15)-(16)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels
import Definitions.hex_17.hex_f2.Def_QCapStrongConverse_Tilted

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Theorem 3 (Integral representations).** arXiv:2609.08998v1, Theorem 3, p. 5,
Eqs. (15)–(16). For every finite-dimensional channel `ℳ` (Stinespring isometry
`U : A → B ⊗ E`) and every `α > 1`, with `s_α = (α − 1)/α`:
(15) `Q^{(1)}_α(ℳ) = sup_{ρ_A} (1/s_α) ∫_0^{s_α} [H(B)_{ζ(u)} − H(E)_{ζ(u)}] du`, where `ζ(u)` is the
tilted state (35) of the Stinespring output `UρU†` at `u` (supports restricted for singular
marginals, p. 14), and each integrand is interval integrable;
(16) `C^{(1)}_α(ℳ) = sup_{{ρ^x_A}} (1/s_α) ∫_0^{s_α} I(X : B)_{ξ(u)} du`, the supremum over finite
families of pure inputs, where `ξ(u)` is the c-q tilted state (56) at `u` built from saddle data of
Lemma 9 for the family `ω^x_BE = Uψ^xU†` (the distribution optimized separately at each `u`): a
selection of saddle data exists, and for every selection the identity holds and the integrands
are interval integrable. -/
theorem theorem_3 {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U) (α : ℝ) (hα : 1 < α) :
    -- (15)
    (Q1alpha U α = ⨆ ρ : {ρ : Matrix A A ℂ // IsDensity ρ},
        (1 / sAlpha α) * ∫ u in (0 : ℝ)..sAlpha α,
          (vnEntropy (ptraceRight (tiltedState (stineOut U ρ.1) u)) -
            vnEntropy (ptraceLeft (tiltedState (stineOut U ρ.1) u))) ∧
      ∀ ρ : Matrix A A ℂ, IsDensity ρ →
        IntervalIntegrable (fun u => vnEntropy (ptraceRight (tiltedState (stineOut U ρ) u)) -
          vnEntropy (ptraceLeft (tiltedState (stineOut U ρ) u))) MeasureTheory.volume 0
          (sAlpha α)) ∧
    -- (16)
    ((∃ sel : (F : PureFamily A) → ℝ → (Fin F.1 → ℝ) × Matrix B B ℂ × (Fin F.1 → Matrix E E ℂ),
        ∀ (F : PureFamily A) (u : ℝ), u ∈ Set.Ioo 0 (sAlpha α) →
          IsSaddleData (famOut U F.2.1) u (sel F u).1 (sel F u).2.1 (sel F u).2.2) ∧
      ∀ sel : (F : PureFamily A) → ℝ → (Fin F.1 → ℝ) × Matrix B B ℂ × (Fin F.1 → Matrix E E ℂ),
        (∀ (F : PureFamily A) (u : ℝ), u ∈ Set.Ioo 0 (sAlpha α) →
          IsSaddleData (famOut U F.2.1) u (sel F u).1 (sel F u).2.1 (sel F u).2.2) →
        C1alpha U α = ⨆ F : PureFamily A,
            (1 / sAlpha α) * ∫ u in (0 : ℝ)..sAlpha α,
              mutualInfo (xiXB (famOut U F.2.1) u (sel F u).1 (sel F u).2.1 (sel F u).2.2) ∧
          ∀ F : PureFamily A, IntervalIntegrable
            (fun u => mutualInfo (xiXB (famOut U F.2.1) u (sel F u).1 (sel F u).2.1
              (sel F u).2.2)) MeasureTheory.volume 0 (sAlpha α)) := by sorry

end QCapStrongConverse
