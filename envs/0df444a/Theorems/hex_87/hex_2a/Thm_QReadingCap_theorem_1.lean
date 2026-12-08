-- Prove2me | Theorems.hex_87.hex_2a.Thm_QReadingCap_theorem_1
-- name    : QReadingCap.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:59.621729+00:00
-- url     : https://prove2.me/theorems/872a48ec-25fb-5c08-bb34-81a37e21da09
-- title:
--   Theorem 1 — strong converse bound $\tilde C(\mathcal E_X)\le\max_{p_X}I(X;E)_\theta$ for environment-parametrized memory cells
-- statement:
--   Let $X$ be a nonempty finite alphabet and let $\{N^x_{B'\to B}\}_{x\in X}$ be a memory cell of quantum channels between separable systems $B'$, $B$ (finite- or infinite-dimensional) that is environment-parametrized with environment states $\{\theta^x_E\}$ of finite entropy: there is one channel $F_{B'E\to B}$ with $N^x(\rho)=F(\rho\otimes\theta^x)$ for all states $\rho$ and all $x$. Then its strong converse quantum reading capacity (adaptive strategies; the reader's registers are finite-dimensional of any dimension or separable) satisfies
--   $$\tilde C(\mathcal E_X)\le\max_{p_X}I(X;E)_\theta,\qquad \theta_{XE}=\sum_xp_X(x)|x\rangle\langle x|_X\otimes\theta^x_E .$$
--
--   Differences from the source:
--   - reading: Hilbert spaces H_B′, H_B, H_E of unrestricted dimension (Section II-A) and reader systems of arbitrary dimension → separable systems: countable index types β′, β, γ (finite or infinite); reader registers Fin d (every d) or ℓ²(ℕ) (codesAdaptiveSep); reason: the paper applies Theorem 1 to the infinite-dimensional thermal cell ('follows directly from Theorem 1', (VI.60), p. 14), so the statement covers infinite dimension; every system the paper uses is separable, and finite types are the finite-dimensional case
--   - reading: I(X;E)_θ = H(X)_θ + H(E)_θ − H(XE)_θ ((II.10)) for the environment states θ^x_E → hθ : DepolGaussian.vnEntropy (θ x) ≠ ⊤ for every x, and I(X;E) = mutualInfo (cqState p θ) (entropies in bits); reason: (II.10) is a difference of finite numbers only when the θ^x have finite entropy; this holds for every cell the paper treats (finite-dimensional cells and the thermal states of (VI.33)), and it keeps the real-valued entropy from taking a junk value
--   - encoding: quantum channels N^x_{B′→B} and the interaction channel F_{B′E→B} (CPTP maps) → maps with a countable Kraus family (hN : IsKrausChannel (N x); IsEnvParamSep: IsKrausChannel F, N x ρ = F (ρ ⊗ θ x) on states); reason: every channel between separable spaces has a countable Kraus decomposition (padded with zero operators if finite); same instances
--   - encoding: reader memory systems R_1, …, R_n of arbitrary dimensions and adaptive channels A^i_{R_iB_i→R_{i+1}B′_{i+1}} → one register (Fin d, d arbitrary, or ℕ) in every round; adaptive channels are ℕ-indexed Kraus families; A k is used after call k+1; reason: a smaller register embeds isometrically in a common larger one and a finite Kraus family pads with zero operators, so exactly the same success probabilities arise
--   - reading: an (n, R ∓ δ, ε) code (Definitions 7, 9) → a protocol with n calls, m messages, (1/n) log₂ m ≥ R ∓ δ and success probability ≥ 1 − ε; reason: log₂|M| = n(R ∓ δ) exactly is rarely attainable (|M| an integer); the rate-at-least reading is the standard one (BRIEF reading)
--   - encoding: capacity = supremum (infimum) of a set of real rates → sSup / sInf of the rate set in EReal (sInf ∅ = ⊤); reason: Lean convention avoiding the junk values of sSup/sInf on ℝ; same values
--   - encoding: alphabet X = {1, …, |X|}, |X| a positive integer → a nonempty finite type χ; reason: relabelling; same instances
--   - encoding: H(ρ) = −Tr ρ log₂ ρ (bits, 0 log 0 = 0) → ent ρ = real value of the published DepolGaussian.vnEntropy (∑ −λ log₂ λ over a spectral decomposition, in [0, ∞]); reason: the entropies used are finite (hθ, and mixtures of finitely many finite-entropy states), so the real value is exact
--   - encoding: max_{p_X} → ⨆ over probability vectors p : χ → ℝ (IsProb p), in EReal; reason: a continuous function on the compact simplex attains its supremum; same value
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Theorem 1

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_ee.hex_69.Def_QReadingCap_Operators
import Definitions.hex_0f.hex_56.Def_QReadingCap_Divergences
import Definitions.hex_67.hex_58.Def_QReadingCap_Protocols
import Definitions.hex_ce.hex_a5.Def_WildeQIT_EntManip_IsLOCC
import Definitions.hex_2b.hex_9f.Def_QReadingCap_CellClasses
import Definitions.hex_a7.hex_be.Def_QReadingCap_Examples
import Definitions.hex_07.hex_20.Def_QReadingCap_Bosonic

/-!
Das, Wilde, *Quantum reading capacity: General definition and bounds*, arXiv:1703.03706v3.

Theorem 1 (p. 8, (V.28)): "The strong converse quantum reading capacity of any
environment-parametrized memory cell E_X = {N^x_{B′→B}}_{x∈X} with associated environment states
{θ^x_E}_{x∈X}, as given in Definition 3, is bounded from above as C̃(E_X) ≤ max_{p_X} I(X; E)_θ,
where θ_XE is defined in (V.24)" (θ_XE = Σ_x p_X(x)|x⟩⟨x|_X ⊗ θ^x_E).

Systems are separable (countable index types, finite or infinite): the paper's Hilbert spaces are
not restricted, and its converse (VI.60) for the bosonic thermal cell "follows directly from
Theorem 1". The environment states have finite entropy, so `I(X;E)_θ = H(E) + H(X) − H(XE)`
((II.10)) is a difference of finite numbers.
-/

open scoped Matrix ComplexOrder Kronecker

namespace QReadingCap

theorem theorem_1 {χ β' β γ : Type} [Fintype χ] [DecidableEq χ] [Nonempty χ] [Countable β']
    [Countable β] [Countable γ]
    (N : Cell χ β' β) (hN : ∀ x, IsKrausChannel (N x)) (θ : χ → Matrix γ γ ℂ)
    (hEP : IsEnvParamSep N θ) (hθ : ∀ x, DepolGaussian.vnEntropy (θ x) ≠ ⊤) :
    strongConverseReadingCapacitySep N ≤
      ⨆ (p : χ → ℝ) (_ : IsProb p), ((mutualInfo (cqState p θ) : ℝ) : EReal) := by sorry

end QReadingCap
