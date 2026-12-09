-- Prove2me | Theorems.hex_d9.hex_37.Thm_QCapNoEncoding_eq_6
-- name    : QCapNoEncoding.eq_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:41:32.245212+00:00
-- url     : https://prove2.me/theorems/d9378f1e-3762-51c7-96cc-cb8a73136c5e
-- title:
--   Main result (Eq. (6)) — $Q_E\le\lim_N\frac1N\max_\rho I_c(\rho,\chi^{\otimes N})$
-- statement:
--   For every linear trace-preserving completely positive channel $\chi$ from a nonzero finite-dimensional $H_{\rm in}$ to a finite-dimensional $H_{\rm out}$, the limit
--   $$L=\lim_{N\to\infty}\frac1N\max_\rho I_c(\rho,\chi^{\otimes N})$$
--   exists (the maximum ranging over all density operators $\rho$ on $H_{\rm in}^{\otimes N}$), the set in Definition 1 is nonempty and bounded above, and the quantum capacity satisfies $Q_E(\chi)\le L$ (6).
--
--   Differences from the source:
--   - encoding: max over ρ → capUnitaryN (published BNSNoisyChannel.Capacity): sSup of the attained values of I_c(ρ, χ^{⊗N}) over density operators ρ on H_in^{⊗N}; reason: the set is nonempty and bounded, and the maximum is attained, so sSup is the same number
--   - encoding: lim_{N→∞} → there is L with (1/N) capUnitaryN → L, and Q_E ≤ L; reason: the statement concludes that the limit exists; no default value of a divergent limit enters it
--   - encoding: sup in Definition 1 → sSup, with the conclusion that its set is nonempty and bounded above; reason: no default value of sSup carries the inequality
--   - encoding: nonzero Hilbert spaces (standing assumption) → [Nonempty a] for the input space; reason: a trace-preserving channel from a nonzero space forces a nonzero output space
--   - reading: ρ 'on a block of N copies of the input Hilbert space', E and D acting 'on such block density operators' (p. 3), in Definition 1 → ρ on H_in^{⊗N}, E : L(H_in^{⊗N}) → L(H_in^{⊗N}), D : L(H_out^{⊗N}) → L(H_in^{⊗N}), N ≥ 1 (QESet); reason: the composition D∘χ^{⊗N}∘E must map the space of ρ to itself for F_e to be defined
-- source:
--   Barnum, Smolin, Terhal, The quantum capacity is properly defined without encodings, arXiv:quant-ph/9711032v2, Main result (Eq. (6)), p. 5

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic
import Definitions.hex_13.hex_2d.Def_QCapNoEncoding_Capacity
import Definitions.hex_66.hex_8c.Def_BNSNoisyChannel_Capacity

open Matrix Filter Topology
open scoped ComplexOrder

namespace QCapNoEncoding

open BNSNoisyChannel

/-- Main result, Eq. (6) (p. 5): for every trace-preserving completely positive channel `χ` from
`ℂ^a` (nonzero) to `ℂ^b`, the sequence `(1/N) max_ρ I_c(ρ, χ^{⊗N})` (maximum over all density
operators `ρ` on `H_in^{⊗N}`, written as the supremum `capUnitaryN`) converges to a real limit `L`,
the set defining `Q_E(χ)` is nonempty and bounded above, and `Q_E(χ) ≤ L`. -/
theorem eq_6 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (χ : Op a b) (hχ : IsChannel χ) :
    ∃ L : ℝ, Tendsto (fun N : ℕ => capUnitaryN χ N / N) atTop (𝓝 L) ∧
      (QESet χ).Nonempty ∧ BddAbove (QESet χ) ∧ QE χ ≤ L := by sorry

end QCapNoEncoding
