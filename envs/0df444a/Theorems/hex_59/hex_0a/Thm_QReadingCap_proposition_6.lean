-- Prove2me | Theorems.hex_59.hex_0a.Thm_QReadingCap_proposition_6
-- name    : QReadingCap.proposition_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:02.054678+00:00
-- url     : https://prove2.me/theorems/590a136a-5b43-5452-ab81-a4354186f7e6
-- title:
--   Proposition 6 (corrected: $\eta=1$ only with a single noise value; false at $\eta=1$ as printed) — thermal memory cell: $C(\mathcal E_{X,\eta})=\sup_{p_X}[H(\theta)-\sum_xp_X(x)H(\theta^x)]$
-- statement:
--   Let $\eta\in[0,1]$ and let $X$ be a finite nonempty alphabet whose letter $x$ has excess noise $\nu(x)\ge0$, where $\eta<1$ unless all noise values $\nu(x)$ are equal. The thermal memory cell $\mathcal E_{X,\eta}=\{E^{\nu(x),\eta}\}_x$, $E^{N,\eta}(\rho)=\operatorname{Tr}_{E'}[U_\eta(\rho\otimes\theta(N))U_\eta^\dagger]$ with the beamsplitter $U_\eta$ of (VI.31)–(VI.32) and the thermal state $\theta(N)$ of (VI.33), acting on the single-mode Fock space, has quantum reading capacity (adaptive strategies, separable registers, no energy constraint)
--   $$C(\mathcal E_{X,\eta})=\sup_{p_X}\Big[H\Big(\sum_xp_X(x)\theta^{\nu(x)}\Big)-\sum_xp_X(x)H(\theta^{\nu(x)})\Big]\quad\text{(bits)}.$$
--
--   **Source note** The page states the result for $\eta\in[0,1]$. At $\eta=1$ the beamsplitter passes the input through ($\hat b=\hat a$), every channel is the identity, the cell carries no information and $C=0$, while the right side is positive for two distinct noise values. The achievability step needs $\eta<1$: the exact covariance entry $a_s=\frac{(1+N_S)(1-\eta)x}{1+(1-\eta)N_S}+\frac12$ tends to $x+\frac12$ only for $\eta<1$ (DISPROOF.md). With a single noise value both sides are $0$ at $\eta=1$, so only $\eta=1$ with two distinct noise values is excluded.
--
--   Differences from the source:
--   - correction: known transmissivity parameter η ∈ [0, 1] (p. 13) → hη0 : 0 ≤ η, hη1 : η ≤ 1, hcorr : η < 1 ∨ ∀ x y, ν x = ν y; reason: false as printed at η = 1 with two distinct noise values: E^{x,1} is the identity channel, so C(E_{X,1}) = 0, while the right side is the Holevo quantity of {θ^x} > 0 (e.g. noise values {0, 1} with uniform p: H(½θ(0) + ½θ(1)) − ½H(θ(0)) − ½H(θ(1)) = (−¾ log₂ ¾ + 1) − 1 ≈ 0.311 bits); the proof's a_s = (1+N_S)(1−η)x/(1+(1−η)N_S) + 1/2 → x + 1/2 needs η < 1 (the O(1/N_S) of (VI.51) hides 1/(1−η)). Excluded case: exactly η = 1 with two distinct noise values; at η = 1 with one noise value both sides are 0 and the case is kept (DISPROOF.md)
--   - reading: ∫ dx p_X(x) H(θ^x) and θ = ∫ dx p_X(x) θ^x → finite sums Σ_{x∈χ}; reason: X is a finite alphabet (Section III) and the proof writes Σ_{x∈X} in (VI.39)–(VI.41)
--   - generalization: X is a set of excess-noise values x, θ^x = θ(N_B = x) → letters x of a finite type χ with noise ν x ≥ 0 (ν need not be injective); reason: a repeated noise value duplicates a channel and a state, which changes neither side; ν = inclusion is the source's case
--   - reading: quantum reading capacity C (Definition 8) of a bosonic cell → readingCapacityBos: adaptive protocols with registers ℓ²(ℕ), no energy constraint; reason: every separable register embeds isometrically in ℓ²(ℕ); the achievability lets N_S → ∞, so no energy constraint is intended
--   - encoding: beamsplitter unitary U_{B′E→BE′} given by the Heisenberg relations (VI.31)–(VI.32) → its Fock-basis matrix bsMatrix η; reason: the relations determine U up to the phase convention fixed by them; same channel
--   - encoding: capacity = supremum (infimum) of a set of real rates → sSup / sInf of the rate set in EReal (sInf ∅ = ⊤); reason: Lean convention avoiding the junk values of sSup/sInf on ℝ; same values
--   - encoding: H(ρ) = −Tr ρ log₂ ρ (bits, 0 log 0 = 0) → ent ρ = real value of the published DepolGaussian.vnEntropy (∑ −λ log₂ λ over a spectral decomposition, in [0, ∞]); reason: the entropy of every state used is finite, so the real value is exact
--   - encoding: max_{p_X} → ⨆ over probability vectors p : χ → ℝ (IsProb p), in EReal; reason: a continuous function on the compact simplex attains its supremum; same value
--   - encoding: alphabet X = {1, …, |X|}, |X| a positive integer → a nonempty finite type χ; reason: relabelling; same instances
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Proposition 6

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

Proposition 6 (p. 13, (VI.34)), corrected by excluding η = 1 with two distinct noise values: "The quantum reading capacity
C(E_{X,η}) of the thermal memory cell E_{X,η} = {E^{x,η}}_x (as described above) is equal to
C(E_{X,η}) = sup_{p_X} [H(θ) − ∫ dx p_X(x) H(θ^x)], where p_X is a probability distribution for the
parameter x and θ = ∫ dx p_X(x) θ^x." As printed (η ∈ [0,1], p. 13) it is false at η = 1: every
E^{x,1} is the identity channel, so C = 0, while the right side is > 0 for two distinct noise values.
At η = 1 with a single noise value both sides are 0, so that case is kept (`hcorr`).
-/

open scoped Matrix ComplexOrder Kronecker

namespace QReadingCap

theorem proposition_6 {χ : Type} [Fintype χ] [DecidableEq χ] [Nonempty χ]
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ν : χ → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (hcorr : η < 1 ∨ ∀ x y, ν x = ν y) :
    readingCapacityBos (thermalCell η ν) =
      ⨆ (p : χ → ℝ) (_ : IsProb p),
        ((ent (∑ x, (p x : ℂ) • thermalState (ν x)) - ∑ x, p x * ent (thermalState (ν x)) : ℝ) :
          EReal) := by sorry

end QReadingCap
