-- Prove2me | Theorems.hex_5a.hex_6a.Thm_QReadingCap_corollary_5
-- name    : QReadingCap.corollary_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:53.604213+00:00
-- url     : https://prove2.me/theorems/5a6a812f-35b2-59b6-bfab-cbc6539242e3
-- title:
--   Corollary 5 — qudit depolarizing memory cell: $C(\mathcal D^q_X)=2\log_2d+(1-q+\frac q{d^2})\log_2(1-q+\frac q{d^2})+(d^2-1)\frac q{d^2}\log_2\frac q{d^2}$
-- statement:
--   For every $d\ge2$ and $q\in[0,\frac{d^2}{d^2-1}]$, the qudit depolarizing memory cell $\mathcal D^q_X=\{D^q(\sigma_w\cdot\sigma_w^\dagger)\}_w$, $D^q(\rho)=(1-q)\rho+q\operatorname{Tr}(\rho)I/d$, has quantum reading capacity
--   $$C(\mathcal D^q_X)=2\log_2d+\Big(1-q+\frac q{d^2}\Big)\log_2\Big(1-q+\frac q{d^2}\Big)+(d^2-1)\frac q{d^2}\log_2\frac q{d^2},$$
--   with $0\log_20=0$.
--
--   Differences from the source:
--   - encoding: reader memory systems R_1, …, R_n of arbitrary dimensions and adaptive channels A^i_{R_iB_i→R_{i+1}B′_{i+1}} → one register Fin d in every round (d arbitrary); adaptive channels are ℕ-indexed Kraus families; A k is used after call k+1; reason: a smaller register embeds isometrically in a common larger one and a finite Kraus family pads with zero operators, so exactly the same success probabilities arise
--   - reading: an (n, R ∓ δ, ε) code (Definitions 7, 9) → a protocol with n calls, m messages, (1/n) log₂ m ≥ R ∓ δ and success probability ≥ 1 − ε; reason: log₂|M| = n(R ∓ δ) exactly is rarely attainable (|M| an integer); the rate-at-least reading is the standard one (BRIEF reading)
--   - encoding: capacity = supremum (infimum) of a set of real rates → sSup / sInf of the rate set in EReal (sInf ∅ = ⊤); reason: Lean convention avoiding the junk values of sSup/sInf on ℝ; same values
--   - reading: dim H_B′ = d with q ∈ [0, d²/(d²−1)] → 2 ≤ d; reason: the range is undefined at d = 1 (division by 0); implicit in the source
--   - encoding: t log₂ t at t = 0 (q = 0, or 1 − q + q/d² = 0 at q = d²/(d²−1)) → Real.logb 2 0 = 0, so the Lean term is 0; reason: agrees with the 0 log 0 = 0 convention of (II.5)
--   - reading: 'is equal to the entanglement-assisted classical capacity of the depolarizing channel D^q [65]' → only the displayed value (VI.30); reason: the identification quotes [65]
--   - encoding: index set W, |W| = d² → Fin d × Fin d; reason: the paper's bijection w = k + d·l
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Corollary 5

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

Corollary 5 (p. 13, (VI.30)): "The quantum reading capacity C(D^q_X) of the qudit depolarizing
memory cell D^q_X (Definition 13) is equal to the entanglement-assisted classical capacity of the
depolarizing channel D^q [65]: C(D^q_X) = 2 log₂ d + (1 − q + q/d²) log₂(1 − q + q/d²)
+ (d² − 1) (q/d²) log₂(q/d²)."
-/

open scoped Matrix ComplexOrder Kronecker

namespace QReadingCap

theorem corollary_5 (d : ℕ) (hd : 2 ≤ d) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)) :
    readingCapacity (depolarizingCell d q) =
      ((2 * Real.logb 2 d + (1 - q + q / (d : ℝ) ^ 2) * Real.logb 2 (1 - q + q / (d : ℝ) ^ 2) +
          ((d : ℝ) ^ 2 - 1) * (q / (d : ℝ) ^ 2) * Real.logb 2 (q / (d : ℝ) ^ 2) : ℝ) :
        EReal) := by sorry

end QReadingCap
