-- Prove2me | Theorems.hex_77.hex_15.Thm_QCapNoEncoding_eq_5
-- name    : QCapNoEncoding.eq_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:41:29.613143+00:00
-- url     : https://prove2.me/theorems/771530e6-efbb-58ad-acdb-b991043078fd
-- title:
--   Main result (Eq. (5)) — $Q_E=Q_E^{\rm no\ encoding}$: the encoding in Definition 1 is not needed
-- statement:
--   For every linear trace-preserving completely positive channel $\chi$ from a nonzero finite-dimensional $H_{\rm in}$ to a finite-dimensional $H_{\rm out}$, the maximization over encodings in Definition 1 is not necessary:
--   $$Q_E(\chi)=Q_E^{\rm no\ encoding}(\chi)\qquad(5),$$
--   where $Q_E$ is Definition 1 (Eq. (2)) and $Q_E^{\rm no\ encoding}$ is defined exactly as $Q_E$ but without the encoding map. Both defining sets are nonempty and bounded above, so both suprema are genuine.
--
--   Differences from the source:
--   - reading: ρ 'on a block of N copies of the input Hilbert space', E and D acting 'on such block density operators' (p. 3) → ρ on H_in^{⊗N}, E : L(H_in^{⊗N}) → L(H_in^{⊗N}), D : L(H_out^{⊗N}) → L(H_in^{⊗N}), N ≥ 1; reason: the composition D∘χ^{⊗N}∘E must map the space of ρ to itself for F_e to be defined
--   - encoding: sup of the set in (2) and of its no-encoding version → sSup, with the conclusion that both sets are nonempty and bounded above; reason: no default value of sSup (empty or unbounded set) carries the equality
--   - encoding: nonzero Hilbert spaces (standing assumption) → [Nonempty a] for the input space; reason: a trace-preserving channel from a nonzero space forces a nonzero output space, so no separate hypothesis on b is needed
-- source:
--   Barnum, Smolin, Terhal, The quantum capacity is properly defined without encodings, arXiv:quant-ph/9711032v2, Main result (Eq. (5)), p. 5

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic
import Definitions.hex_13.hex_2d.Def_QCapNoEncoding_Capacity

open Matrix
open scoped ComplexOrder

namespace QCapNoEncoding

open BNSNoisyChannel

/-- Main result, Eq. (5) (p. 5): for every trace-preserving completely positive channel `χ` from
`ℂ^a` (nonzero) to `ℂ^b`, the sets defining `Q_E(χ)` (Definition 1) and `Q_E^{no encoding}(χ)` are
nonempty and bounded above, and `Q_E(χ) = Q_E^{no encoding}(χ)`. -/
theorem eq_5 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (χ : Op a b) (hχ : IsChannel χ) :
    (QESet χ).Nonempty ∧ BddAbove (QESet χ) ∧
      (QENoEncSet χ).Nonempty ∧ BddAbove (QENoEncSet χ) ∧
      QE χ = QENoEnc χ := by sorry

end QCapNoEncoding
