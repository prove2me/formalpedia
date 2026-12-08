-- Prove2me | Theorems.hex_67.hex_23.Thm_QReadingCap_theorem_2
-- name    : QReadingCap.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:59.319829+00:00
-- url     : https://prove2.me/theorems/6723a231-0d1c-5cc2-9fa9-dac0afe97d25
-- title:
--   Theorem 2 — weak converse $C(\mathcal S_X)\le\sup[I(X;B|R)_\omega-I(X;B'|R)_\rho]$ for every memory cell
-- statement:
--   For every memory cell $\{N^x_{B'\to B}\}_{x\in X}$ of finite-dimensional channels, the quantum reading capacity (adaptive strategies) satisfies
--   $$C(\mathcal S_X)\le\sup\big[I(X;B|R)_\omega-I(X;B'|R)_\rho\big],$$
--   the supremum over every finite reference dimension $\dim\mathcal H_R$, every distribution $p_X$ and states $\rho^x_{RB'}$, with $\omega_{XRB}=\sum_xp_X(x)|x\rangle\langle x|\otimes N^x(\rho^x_{RB'})$ and $\rho_{XRB'}=\sum_xp_X(x)|x\rangle\langle x|\otimes\rho^x_{RB'}$.
--
--   Differences from the source:
--   - reading: Hilbert spaces H_B′, H_B, H_E and reader systems of arbitrary dimension (Section II-A) → finite-dimensional B′, B, E (finite index types); reader registers of every finite dimension; reason: the proofs rest on finite-dimensional tools ([57], [41], [53] 'in finite dimensions', [31]); Definition 1's one-design I/d and the maximally entangled Φ exist only in finite dimension (BRIEF standing assumption on dimension)
--   - encoding: quantum channels N^x_{B′→B} (CPTP maps) forming the memory cell → N : χ → WildeQIT.QChannel β' β (published Kraus form), cell x ↦ (N x).apply; reason: every finite-dimensional channel has a Kraus form; same instances
--   - encoding: reader memory systems R_1, …, R_n of arbitrary dimensions and adaptive channels A^i_{R_iB_i→R_{i+1}B′_{i+1}} → one register Fin d in every round (d arbitrary); adaptive channels are ℕ-indexed Kraus families; A k is used after call k+1; reason: a smaller register embeds isometrically in a common larger one and a finite Kraus family pads with zero operators, so exactly the same success probabilities arise
--   - reading: an (n, R ∓ δ, ε) code (Definitions 7, 9) → a protocol with n calls, m messages, (1/n) log₂ m ≥ R ∓ δ and success probability ≥ 1 − ε; reason: log₂|M| = n(R ∓ δ) exactly is rarely attainable (|M| an integer); the rate-at-least reading is the standard one (BRIEF reading)
--   - encoding: capacity = supremum (infimum) of a set of real rates → sSup / sInf of the rate set in EReal (sInf ∅ = ⊤); reason: Lean convention avoiding the junk values of sSup/sInf on ℝ; same values
--   - encoding: alphabet X = {1, …, |X|}, |X| a positive integer → a nonempty finite type χ; reason: relabelling; same instances
--   - encoding: H(ρ) = −Tr ρ log₂ ρ (bits, 0 log 0 = 0) → ent ρ = real value of the published DepolGaussian.vnEntropy (∑ −λ log₂ λ over a spectral decomposition, in [0, ∞]); reason: the entropy of every state used is finite, so the real value is exact
--   - reading: sup_{ρ_XRB′} … and the dimension of the Hilbert space H_R can be unbounded → ⨆ over d : ℕ, p with IsProb p and states ρ x on Fin d × B′, in EReal; reason: 'can be unbounded' = every finite reference dimension is allowed (BRIEF reading)
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Theorem 2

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

Theorem 2 (p. 10, (V.57)–(V.59)): "The quantum reading capacity of a quantum memory cell
S_X = {N^x_{B′→B}}_X is bounded from above as C(S_X) ≤ sup_{ρ_XRB′} [I(X; B|R)_ω − I(X; B′|R)_ρ],
where ω_XRB = Σ_x p_X(x)|x⟩⟨x|_X ⊗ N^x_{B′→B}(ρ^x_{RB′}), ρ_XRB′ = Σ_x p_X(x)|x⟩⟨x|_X ⊗ ρ^x_{RB′},
and the dimension of the Hilbert space H_R can be unbounded."
-/

open scoped Matrix ComplexOrder Kronecker

namespace QReadingCap

theorem theorem_2 {χ β' β : Type} [Fintype χ] [DecidableEq χ] [Nonempty χ] [Fintype β'] [DecidableEq β']
    [Fintype β] [DecidableEq β]
    (N : χ → WildeQIT.QChannel β' β) :
    readingCapacity (cellOfQChannels N) ≤
      ⨆ (d : ℕ) (p : χ → ℝ) (_ : IsProb p) (ρ : χ → Matrix (Fin d × β') (Fin d × β') ℂ)
        (_ : ∀ x, IsState (ρ x)),
        ((condMI (cqState p fun x => ampl (N x).apply (ρ x)) - condMI (cqState p ρ) : ℝ) :
          EReal) := by sorry

end QReadingCap
