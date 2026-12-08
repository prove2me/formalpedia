-- Prove2me | Theorems.hex_91.hex_a2.Thm_QReadingCap_corollary_4
-- name    : QReadingCap.corollary_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:45.353294+00:00
-- url     : https://prove2.me/theorems/91a2eed8-2e68-572e-a839-f5da57b21d51
-- title:
--   Corollary 4 — qudit erasure memory cell: $C(\mathcal Q^q_X)=2(1-q)\log_2d$
-- statement:
--   For every $d\ge1$ and $q\in[0,1]$, the qudit erasure memory cell $\mathcal Q^q_X=\{Q^q(\sigma_w\cdot\sigma_w^\dagger)\}_{w\in\{0,\dots,d-1\}^2}$ ($\sigma_w$ the Heisenberg–Weyl operators, $Q^q(\rho)=(1-q)\rho\oplus q\operatorname{Tr}(\rho)|e\rangle\langle e|$) has quantum reading capacity
--   $$C(\mathcal Q^q_X)=2(1-q)\log_2d .$$
--
--   Differences from the source:
--   - encoding: reader memory systems R_1, …, R_n of arbitrary dimensions and adaptive channels A^i_{R_iB_i→R_{i+1}B′_{i+1}} → one register Fin d in every round (d arbitrary); adaptive channels are ℕ-indexed Kraus families; A k is used after call k+1; reason: a smaller register embeds isometrically in a common larger one and a finite Kraus family pads with zero operators, so exactly the same success probabilities arise
--   - reading: an (n, R ∓ δ, ε) code (Definitions 7, 9) → a protocol with n calls, m messages, (1/n) log₂ m ≥ R ∓ δ and success probability ≥ 1 − ε; reason: log₂|M| = n(R ∓ δ) exactly is rarely attainable (|M| an integer); the rate-at-least reading is the standard one (BRIEF reading)
--   - encoding: capacity = supremum (infimum) of a set of real rates → sSup / sInf of the rate set in EReal (sInf ∅ = ⊤); reason: Lean convention avoiding the junk values of sSup/sInf on ℝ; same values
--   - reading: 'is equal to the entanglement-assisted classical capacity of the erasure channel Q^q [65]' → only the displayed value (VI.29); reason: the identification quotes [65]; the planned claim is (VI.29)
--   - encoding: index set W with |W| = d² and w ↔ (k, l) → Fin d × Fin d; reason: the paper's own bijection w = k + d·l
--   - encoding: |e⟩ orthogonal to the support of every input → output space indexed by Option (Fin d), none = |e⟩; reason: C^d ⊕ C
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Corollary 4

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

Corollary 4 (p. 13, (VI.29)): "The quantum reading capacity C(Q^q_X) of the qudit erasure memory
cell Q^q_X (Definition 12) is equal to the entanglement-assisted classical capacity of the erasure
channel Q^q [65]: C(Q^q_X) = 2(1 − q) log₂ d."
-/

open scoped Matrix ComplexOrder Kronecker

namespace QReadingCap

theorem corollary_4 (d : ℕ) (hd : 1 ≤ d) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    readingCapacity (erasureCell d q) = ((2 * (1 - q) * Real.logb 2 d : ℝ) : EReal) := by sorry

end QReadingCap
