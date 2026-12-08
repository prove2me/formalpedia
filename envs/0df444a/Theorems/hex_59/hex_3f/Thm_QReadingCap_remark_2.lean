-- Prove2me | Theorems.hex_59.hex_3f.Thm_QReadingCap_remark_2
-- name    : QReadingCap.remark_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:52.960774+00:00
-- url     : https://prove2.me/theorems/593f2f1d-402d-591b-b2a7-8d87404eccb1
-- title:
--   Remark 2 — with Choi resource states, $C(\mathcal T_X)=\max_{p_X}I(X;RB)_\omega$
-- statement:
--   Let $\{N^x_{B'\to B}\}$ be finite-dimensional channels ($\dim B'\ge1$) forming a jointly teleportation-simulable memory cell whose resource states are the Choi states $\omega^x_{RB}=(\mathrm{id}_R\otimes N^x)(\Phi_{RB'})$, $R\cong B'$. Then the quantum reading capacity equals the bound of Corollary 2:
--   $$C(\mathcal T_X)=\max_{p_X}I(X;RB)_\omega .$$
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
--   - reading: 'the upper bound in Corollary 1 is achieved in such a case by invoking [57, Theorem 4]' → readingCapacity = ⨆_p I(X;RB)_ω; reason: Corollary 1 is excluded (second-order, V3); its first-order content is this identity, the form used in (VI.5) (BRIEF reading)
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Remark 2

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

Remark 2 (p. 9): "The quantum reading capacity is achieved for a jointly teleportation-simulable
memory cell T_X when, for all x ∈ X, ω^x_RB is equal to the Choi state of the channel N^x_{B′→B}.
More precisely, the upper bound in Corollary 1 is achieved in such a case by invoking [57, Theorem 4]."
-/

open scoped Matrix ComplexOrder Kronecker

namespace QReadingCap

theorem remark_2 {χ β' β : Type} [Fintype χ] [DecidableEq χ] [Nonempty χ] [Fintype β'] [DecidableEq β']
    [Fintype β] [DecidableEq β] [Nonempty β']
    (N : χ → WildeQIT.QChannel β' β)
    (hN : IsJTS (cellOfQChannels N) (fun x => choiState (N x).apply)) :
    readingCapacity (cellOfQChannels N) =
      ⨆ (p : χ → ℝ) (_ : IsProb p),
        ((mutualInfo (cqState p fun x => choiState (N x).apply) : ℝ) : EReal) := by sorry

end QReadingCap
