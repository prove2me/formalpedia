-- Prove2me | Theorems.hex_69.hex_51.Thm_QReadingCap_theorem_3
-- name    : QReadingCap.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:59.855474+00:00
-- url     : https://prove2.me/theorems/69514ff1-6d8b-5cba-8d38-f2026d443b2a
-- title:
--   Theorem 3 — $C(\mathcal N^{\mathrm{cov}}_G)=I(R;B)_{\mathcal N(\Phi)}$ for a covariant channel
-- statement:
--   Let $G$ be a finite group, $U$ a projective unitary representation of $G$ on $\mathcal H_{B'}$ ($\dim\ge1$) that is a unitary one-design, $V$ a projective unitary representation on $\mathcal H_B$, and $\mathcal N_{B'\to B}$ a finite-dimensional channel covariant with respect to $(U,V)$. Then the quantum reading capacity of $\mathcal N^{\mathrm{cov}}_G=\{\mathcal N\circ\mathcal U^g\}_{g\in G}$ is
--   $$C(\mathcal N^{\mathrm{cov}}_G)=I(R;B)_{\mathcal N(\Phi)},\qquad \mathcal N(\Phi)=(\mathrm{id}_R\otimes\mathcal N)(\Phi_{RB'}),$$
--   with $\Phi_{RB'}$ maximally entangled, $R\cong B'$.
--
--   Differences from the source:
--   - reading: Hilbert spaces H_B′, H_B, H_E and reader systems of arbitrary dimension (Section II-A) → finite-dimensional B′, B, E (finite index types); reader registers of every finite dimension; reason: the proofs rest on finite-dimensional tools ([57], [41], [53] 'in finite dimensions', [31]); Definition 1's one-design I/d and the maximally entangled Φ exist only in finite dimension (BRIEF standing assumption on dimension)
--   - encoding: a covariant channel N_{B′→B} → N : WildeQIT.QChannel β' β; reason: every finite-dimensional channel has a Kraus form; same instances
--   - encoding: reader memory systems R_1, …, R_n of arbitrary dimensions and adaptive channels A^i_{R_iB_i→R_{i+1}B′_{i+1}} → one register Fin d in every round (d arbitrary); adaptive channels are ℕ-indexed Kraus families; A k is used after call k+1; reason: a smaller register embeds isometrically in a common larger one and a finite Kraus family pads with zero operators, so exactly the same success probabilities arise
--   - reading: an (n, R ∓ δ, ε) code (Definitions 7, 9) → a protocol with n calls, m messages, (1/n) log₂ m ≥ R ∓ δ and success probability ≥ 1 − ε; reason: log₂|M| = n(R ∓ δ) exactly is rarely attainable (|M| an integer); the rate-at-least reading is the standard one (BRIEF reading)
--   - encoding: capacity = supremum (infimum) of a set of real rates → sSup / sInf of the rate set in EReal (sInf ∅ = ⊤); reason: Lean convention avoiding the junk values of sSup/sInf on ℝ; same values
--   - encoding: H(ρ) = −Tr ρ log₂ ρ (bits, 0 log 0 = 0) → ent ρ = real value of the published DepolGaussian.vnEntropy (∑ −λ log₂ λ over a spectral decomposition, in [0, ∞]); reason: the entropy of every state used is finite, so the real value is exact
--   - reading: 'is equal to the entanglement-assisted classical capacity of N: C(N^cov_G) = I(R; B)_{N(Φ)}' → readingCapacity (ncovCell N.apply U) = I(R;B) of choiState N.apply; reason: the identification with C_EA quotes [65], [66] (BSST); the planned claim is the displayed equality (VI.3)
--   - generalization: representations U, V of G (Section II-D: 'projective unitary representations') → projective unitary representations, U(g)U(h) = c(g,h)U(gh) with |c| = 1; reason: Section II-D itself says projective; genuine representations are the case c = 1, and the Heisenberg–Weyl cells of Corollaries 4–5 need the projective case
--   - encoding: dim H_B′ = d (a qudit system) → [Nonempty β']; reason: excludes only the zero-dimensional space, on which there is no state
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Theorem 3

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

Theorem 3 (p. 12, (VI.3)): "The quantum reading capacity C(N^cov_G) of the jointly covariant
memory cell N^cov_G = {N_{B′→B} ∘ U^g_{B′}}_{g∈G}, as in Definition 11, is equal to the
entanglement-assisted classical capacity of N: C(N^cov_G) = I(R; B)_{N(Φ)}, where
N(Φ) := N_{B′→B}(Φ_RB′) and Φ_RB′ ∈ D(H_RB′) is a maximally entangled state."
-/

open scoped Matrix ComplexOrder Kronecker

namespace QReadingCap

theorem theorem_3 {G β' β : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype β']
    [DecidableEq β'] [Nonempty β'] [Fintype β] [DecidableEq β]
    (N : WildeQIT.QChannel β' β) (U : G → Matrix β' β' ℂ) (V : G → Matrix β β ℂ)
    (hU : IsProjUnitaryRep U) (hV : IsProjUnitaryRep V) (hdesign : IsOneDesign U)
    (hcov : IsCovariant N.apply U V) :
    readingCapacity (ncovCell N.apply U) = ((mutualInfo (choiState N.apply) : ℝ) : EReal) := by sorry

end QReadingCap
