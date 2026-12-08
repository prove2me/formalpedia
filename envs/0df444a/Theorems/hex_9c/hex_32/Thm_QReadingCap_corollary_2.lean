-- Prove2me | Theorems.hex_9c.hex_32.Thm_QReadingCap_corollary_2
-- name    : QReadingCap.corollary_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:25.917696+00:00
-- url     : https://prove2.me/theorems/9c32a12c-14ae-5d41-9995-03772b53afcd
-- title:
--   Corollary 2 — $\tilde C(\mathcal T_X)\le\max_{p_X}I(X;RB)_\omega$ for jointly teleportation-simulable memory cells
-- statement:
--   Let $\{N^x_{B'\to B}\}$ be finite-dimensional channels forming a jointly teleportation-simulable memory cell with resource states $\{\omega^x_{RB}\}$. Then
--   $$\tilde C(\mathcal T_X)\le\max_{p_X}I(X;RB)_\omega,\qquad\omega_{XRB}=\sum_xp_X(x)|x\rangle\langle x|_X\otimes\omega^x_{RB}.$$
--
--   Differences from the source:
--   - reading: Hilbert spaces H_B′, H_B, H_E and reader systems of arbitrary dimension (Section II-A) → finite-dimensional B′, B, E (finite index types); reader registers of every finite dimension; reason: the proofs rest on finite-dimensional tools ([57], [41], [53] 'in finite dimensions', [31]); Definition 1's one-design I/d and the maximally entangled Φ exist only in finite dimension (BRIEF standing assumption on dimension)
--   - encoding: quantum channels N^x_{B′→B} (CPTP maps) forming the memory cell → N : χ → WildeQIT.QChannel β' β (published Kraus form), cell x ↦ (N x).apply; reason: every finite-dimensional channel has a Kraus form; same instances
--   - encoding: reader memory systems R_1, …, R_n of arbitrary dimensions and adaptive channels A^i_{R_iB_i→R_{i+1}B′_{i+1}} → one register Fin d in every round (d arbitrary); adaptive channels are ℕ-indexed Kraus families; A k is used after call k+1; reason: a smaller register embeds isometrically in a common larger one and a finite Kraus family pads with zero operators, so exactly the same success probabilities arise
--   - reading: an (n, R ∓ δ, ε) code (Definitions 7, 9) → a protocol with n calls, m messages, (1/n) log₂ m ≥ R ∓ δ and success probability ≥ 1 − ε; reason: log₂|M| = n(R ∓ δ) exactly is rarely attainable (|M| an integer); the rate-at-least reading is the standard one (BRIEF reading)
--   - encoding: capacity = supremum (infimum) of a set of real rates → sSup / sInf of the rate set in EReal (sInf ∅ = ⊤); reason: Lean convention avoiding the junk values of sSup/sInf on ℝ; same values
--   - encoding: alphabet X = {1, …, |X|}, |X| a positive integer → a nonempty finite type χ; reason: relabelling; same instances
--   - encoding: H(ρ) = −Tr ρ log₂ ρ (bits, 0 log 0 = 0) → ent ρ = real value of the published DepolGaussian.vnEntropy (∑ −λ log₂ λ over a spectral decomposition, in [0, ∞]); reason: the entropy of every state used is finite, so the real value is exact
--   - encoding: max_{p_X} → ⨆ over probability vectors p : χ → ℝ (IsProb p), in EReal; reason: a continuous function on the compact simplex attains its supremum; same value
--   - encoding: LOCC channel L_{B′RB→B} for the cut RB′|B (Definition 4) → IsLOCCToBob: published WildeQIT.EntManip.IsLOCC (finite-dimensional systems) followed by discarding Alice's final system; reason: the rounds (II.22)–(II.23) as printed; the output of L is Bob's B, so Alice's remaining systems are traced out (a local operation)
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Corollary 2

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

Corollary 2 (p. 8, (V.32)–(V.33)): "The strong converse quantum reading capacity of any
jointly teleportation-simulable memory cell T_X = {N^x_{B′→B}}_{x∈X} associated with a set {ω^x_RB}
of resource states is bounded from above as C̃(T_X) ≤ max_{p_X} I(X; RB)_ω, where
ω_XRB = Σ_{x∈X} p_X(x)|x⟩⟨x|_X ⊗ ω^x_RB."
-/

open scoped Matrix ComplexOrder Kronecker

namespace QReadingCap

theorem corollary_2 {χ ρR β' β : Type} [Fintype χ] [DecidableEq χ] [Nonempty χ] [Fintype ρR]
    [DecidableEq ρR] [Fintype β'] [DecidableEq β'] [Fintype β] [DecidableEq β]
    (N : χ → WildeQIT.QChannel β' β) (ω : χ → Matrix (ρR × β) (ρR × β) ℂ)
    (hN : IsJTS (cellOfQChannels N) ω) :
    strongConverseReadingCapacity (cellOfQChannels N) ≤
      ⨆ (p : χ → ℝ) (_ : IsProb p), ((mutualInfo (cqState p ω) : ℝ) : EReal) := by sorry

end QReadingCap
