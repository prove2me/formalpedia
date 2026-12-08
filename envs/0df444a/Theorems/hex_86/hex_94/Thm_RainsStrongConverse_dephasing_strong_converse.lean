-- Prove2me | Theorems.hex_86.hex_94.Thm_RainsStrongConverse_dephasing_strong_converse
-- name    : RainsStrongConverse.dephasing_strong_converse
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:29.163893+00:00
-- url     : https://prove2.me/theorems/86949904-580f-5207-9dfe-4b649fa4ebc2
-- title:
--   Strong converse property for generalized dephasing channels (Section VI) — the hierarchy (81) collapses: $I_c=Q=Q^\dagger=Q_{pp}=Q^\dagger_{pp}=\inf_\ell\frac1\ell R(\mathcal N^{\otimes\ell})=R$
-- statement:
--   For every generalized dephasing channel $\mathcal N$ of the form (82) the hierarchy (81) collapses:
--   $$I_c(\mathcal N)=Q(\mathcal N)=Q^\dagger(\mathcal N)=Q_{pp}(\mathcal N)=Q^\dagger_{pp}(\mathcal N)=\inf_{\ell\ge1}\frac1\ell R(\mathcal N^{\otimes\ell})=R(\mathcal N).$$
--   In particular the quantum capacity of these channels obeys the strong converse property, $Q(\mathcal N)=Q^\dagger(\mathcal N)$, and classical pre- and post-processing does not increase the capacity, $Q(\mathcal N)=Q_{pp}(\mathcal N)$.
--
--   Differences from the source:
--   - reading: "the hierarchy in (81) collapses … strong converse property … pre- and post-processing does not increase the capacity" (in words) → the full chain of equalities between I_c, Q, Q†, Q_pp, Q†_pp, inf_ℓ R(N^{⊗ℓ})/ℓ and R; reason: Q_pp sits between Q and Q†_pp by (18); the chain contains both printed clauses Q = Q† and Q = Q_pp
--   - encoding: N given by its isometric extension (82) → N given by its action (5) on ℂ^d with the standard basis; reason: (5) is tr_E(U · U†) for the U of (82); same channels
--   - encoding: real-valued quantities, with +∞ where a support condition fails → EReal values for D, D̃α, R, R̃α, I_c and the capacities; reason: Lean convention; extended reals carry +∞ and keep empty infima/suprema from defaulting to 0; same instances
--   - encoding: sup over finite reference systems R (pure φ_RA for I_c, states ρ_RA otherwise) → sup over R = ℂ^k, k ∈ ℕ; reason: every finite system is some ℂ^k up to relabelling, which changes no entropy or divergence value; same instances
--   - encoding: auxiliary systems Ã, B̃ of arbitrary dimension chosen by the code → Ã = ℂ^{ta}, B̃ = ℂ^{tb} with ta, tb ∈ ℕ chosen by the code; reason: every finite system is some ℂ^k up to relabelling; same codes
--   - encoding: a fixed maximally entangled state Φ of Schmidt rank M → the standard-basis vector M^{-1/2} Σ_x |x⟩|x⟩; reason: any fixed choice differs by a local unitary, which an LO or LOCC decoder absorbs; same capacities
--   - reading: LOCC operations, defined only by citation of [37], [38] → finite-round LOCC: the closure of one-way rounds (finite instrument on one side, conditioned channel on the other) under composition; reason: the paper gives no definition; this is the standard finite-round class of [37], [38]
--   - encoding: code sequences {C_n}_{n∈ℕ}, ℕ = {1, 2, …} → code sequences indexed by all n ∈ ℕ including 0; reason: the n = 0 term never affects a liminf or a limit; same rates and conclusions
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Strong converse property for generalized dephasing channels (Section VI, p. 9), p. 9

import Mathlib
import Definitions.hex_46.hex_59.Def_RainsStrongConverse_Entropies
import Definitions.hex_16.hex_2b.Def_RainsStrongConverse_Codes
import Definitions.hex_d3.hex_9c.Def_RainsStrongConverse_Examples
open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace RainsStrongConverse

/-- arXiv:1406.2946v4, Section VI (p. 9), strong converse property for generalized dephasing
channels: for every generalized dephasing channel `N` of the form (82) the hierarchy (81)
collapses, `I_c(N) = Q(N) = Q†(N) = Q_pp(N) = Q†_pp(N) = inf_{ℓ≥1} (1/ℓ) R(N^{⊗ℓ}) = R(N)`; in
particular `Q(N) = Q†(N)` (strong converse property) and `Q(N) = Q_pp(N)` (classical pre- and
post-processing does not increase the capacity). -/
theorem dephasing_strong_converse {e : Type} [Fintype e] [DecidableEq e] {d : ℕ} (hd : 0 < d)
    (ψ : Fin d → e → ℂ) (hψ : ∀ x, IsUnitVec (ψ x)) :
    coherentInfo (dephasingChannel ψ) = Q (dephasingChannel ψ) ∧
      Q (dephasingChannel ψ) = Qdag (dephasingChannel ψ) ∧
      Qdag (dephasingChannel ψ) = Qpp (dephasingChannel ψ) ∧
      Qpp (dephasingChannel ψ) = Qdagpp (dephasingChannel ψ) ∧
      Qdagpp (dephasingChannel ψ) = (⨅ (ℓ : ℕ) (_ : 1 ≤ ℓ), (((1 : ℝ) / ℓ : ℝ) : EReal) * rainsInfo (tensorPow (dephasingChannel ψ) ℓ)) ∧
      (⨅ (ℓ : ℕ) (_ : 1 ≤ ℓ), (((1 : ℝ) / ℓ : ℝ) : EReal) * rainsInfo (tensorPow (dephasingChannel ψ) ℓ)) = rainsInfo (dephasingChannel ψ) := by sorry

end RainsStrongConverse
