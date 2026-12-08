-- Prove2me | Theorems.hex_b7.hex_5e.Thm_BrandaoWitnessEnt_eq_51
-- name    : BrandaoWitnessEnt.eq_51
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:53:24.00109+00:00
-- url     : https://prove2.me/theorems/b75e5728-ca8f-5bc7-887d-546b90f5b69e
-- title:
--   Eq. (51) (corrected: requires $P(M)\subseteq M$) — for $P(\rho)=\rho$ the optimization can be restricted to $G$-invariant witnesses
-- statement:
--   Let $G$ be a closed group of product unitaries $U_1\otimes U_2$ on $\mathbb C^a\otimes\mathbb C^b$, with Haar probability measure $\mu$. Let $P(A)=\int_GUAU^\dagger\,d\mu(U)$. Let $C$ be a set such that $M=\mathcal W\cap C$ (bipartite witnesses in $C$) is compact and $P(M)\subseteq M$. If the density operator $\rho$ satisfies $P(\rho)=\rho$, then
--   $$\min_{W\in M}\operatorname{Re}\operatorname{Tr}(W\rho)=\min_{W\in P(M)}\operatorname{Re}\operatorname{Tr}(W\rho),\qquad P(M)=\{W\in M:P(W)=W\},$$
--   and hence $E(\rho)=\max\{0,-\min_{W\in P(M)}\operatorname{Re}\operatorname{Tr}(W\rho)\}$.
--
--   Differences from the source:
--   - correction: no condition on M beyond the standing compactness → hypothesis P(W) ∈ M for every W ∈ M; reason: the step −min_{W∈M} Tr(P(W)ρ) = −min_{W∈P(M)} Tr(Wρ) needs P(W) ∈ M. Without it the claim fails, e.g. M = {W₀} with P(W₀) ≠ W₀ makes P(M) empty. The paper applies (51) only to sets C that are convex, closed and invariant under product unitaries (−nI ⪯ W ⪯ mI, decomposable, W ⪯ I), where P(M) ⊆ M holds. Excluded cases: sets C not mapped into themselves by the twirl
--   - reading: dU the Haar measure of G → a Borel probability measure μ on G invariant under left multiplication; reason: on the compact metrizable group G this is the normalized Haar measure, which is unique
--   - reading: the standing assumption that M is compact (footnote [31]) → hypothesis IsCompact (W ∩ C); reason: the paper's standing assumption; it makes the minima exist
--   - encoding: min → sInf; reason: the value sets are bounded below because M is compact
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Eq. (51), p. 9

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite
import Definitions.hex_82.hex_85.Def_BrandaoWitnessEnt_Bipartite
import Definitions.hex_36.hex_b4.Def_BrandaoWitnessEnt_Twirl

open MeasureTheory
open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Eq. (51)** (p. 9), corrected (adds `P(M) ⊆ M`). Let `G` be a closed group of product
unitaries `U₁ ⊗ U₂` on `ℂ^a ⊗ ℂ^b` with Haar probability measure `μ` (left-invariant), `P` the
twirl `P(A) = ∫ U A U† dμ`, and `C` a set with `M = W ∩ C` compact and mapped into itself by `P`.
If the density operator `ρ` satisfies `P(ρ) = ρ`, then
`min_{W ∈ M} Tr(Wρ) = min_{W ∈ P(M)} Tr(Wρ)` with `P(M) = {W ∈ M | P(W) = W}`, and hence
`E(ρ) = max {0, −min_{W ∈ P(M)} Tr(Wρ)}`. -/
theorem eq_51 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (G : Subgroup (unitaryGroup (a × b) ℂ)) (hG : IsProductUnitaryGroup G)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (C : Set (Matrix (a × b) (a × b) ℂ))
    (hM : IsCompact ({W | IsBipWitness W} ∩ C))
    (hPM : ∀ W ∈ {W | IsBipWitness W} ∩ C, twirl G μ W ∈ {W | IsBipWitness W} ∩ C)
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : IsDensity ρ) (hinv : twirl G μ ρ = ρ) :
    sInf ((fun W => expect W ρ) '' ({W | IsBipWitness W} ∩ C)) =
        sInf ((fun W => expect W ρ) '' ({W | IsBipWitness W} ∩ C ∩ {W | twirl G μ W = W})) ∧
      witnessedEntOf ({W | IsBipWitness W} ∩ C) ρ =
        witnessedEntOf ({W | IsBipWitness W} ∩ C ∩ {W | twirl G μ W = W}) ρ := by sorry

end BrandaoWitnessEnt
