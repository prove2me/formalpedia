-- Prove2me | Theorems.hex_88.hex_29.Thm_QCapNoEncoding_theorem_1
-- name    : QCapNoEncoding.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:39:40.055053+00:00
-- url     : https://prove2.me/theorems/88298617-9d0c-53d9-8d4d-6da1189edfde
-- title:
--   Theorem 1 — an encoding can be traded for an extra decoding: $F_e(\rho',T\circ D\circ\chi^{\otimes N})\ge1-2\epsilon$ and $|S(\rho)-S(\rho')|\le2\sqrt{2\epsilon}\log\dim H_A+2$
-- statement:
--   Let $\chi$ be a linear trace-preserving completely positive channel from $H_{\rm in}$ to $H_{\rm out}$ (finite-dimensional), $N\ge1$, $\rho$ a density operator on a finite-dimensional Hilbert space $H_A$, and $\mathcal E:L(H_A)\to L(H_{\rm in}^{\otimes N})$, $\mathcal D:L(H_{\rm out}^{\otimes N})\to L(H_A)$ linear trace-preserving completely positive operations such that
--   $$F_e(\rho,\mathcal D\circ\chi^{\otimes N}\circ\mathcal E)\ge1-\epsilon\qquad(29)$$
--   for a real number $\epsilon$. Then there exist a density operator $\rho'$ on $H_{\rm in}^{\otimes N}$ and a linear trace-preserving completely positive operation $\mathcal T:L(H_A)\to L(H_{\rm in}^{\otimes N})$ such that
--   $$F_e(\rho',\mathcal T\circ\mathcal D\circ\chi^{\otimes N})\ge1-2\epsilon\qquad(30)$$
--   and
--   $$|S(\rho)-S(\rho')|\le2\sqrt{2\epsilon}\,\log_2\dim H_A+2\qquad(31).$$
--   As printed, no upper bound on $\epsilon$ is assumed (the proof invokes Lemma 2, which needs $\epsilon<1/72$; for larger $\epsilon$ the claim still holds by a continuity bound on the entropy, or trivially once $2\sqrt{2\epsilon}\ge1$).
--
--   Differences from the source:
--   - reading: ρ′ and T with unspecified spaces; E, D with unspecified domains → E : L(H_A) → L(H_in^{⊗N}), D : L(H_out^{⊗N}) → L(H_A), ρ′ a density operator on H_in^{⊗N}, T : L(H_A) → L(H_in^{⊗N}); reason: F_e is defined for a map from a space to itself (Eq. (1)), which fixes the domains of D∘χ^{⊗N}∘E and T∘D∘χ^{⊗N}; the proof takes ρ′ = Tr_A|ψ⟩⟨ψ| on the channel input B′ (p. 12) and T on the decoder output (p. 11)
--   - reading: N, the number of channel uses (implicit) → N ≥ 1; reason: the block size of Definition 1 (p. 2): a block of N copies of the input space
--   - reading: log (base not written in the displayed bound) → Real.logb 2 (log base 2); reason: the paper works in bits throughout: H2 is written with log2 (p. 3) and the erasure capacity 1 - 2p is in qubits
--   - encoding: finite-dimensional Hilbert spaces → finite index types s, a, b, vectors as functions to C and operators as matrices; reason: Lean convention; an empty type makes the hypotheses unsatisfiable (no unit vector or density operator exists), so no instance is added or lost
-- source:
--   Barnum, Smolin, Terhal, The quantum capacity is properly defined without encodings, arXiv:quant-ph/9711032v2, Theorem 1, p. 9

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic

open Matrix
open scoped ComplexOrder

namespace QCapNoEncoding

open BNSNoisyChannel

/-- Theorem 1 (p. 9): let `χ` be a trace-preserving completely positive channel from `H_in = ℂ^a`
to `H_out = ℂ^b`, `N ≥ 1`, `ρ` a density operator on `H_A = ℂ^s`, `E : L(H_A) → L(H_in^{⊗N})` and
`D : L(H_out^{⊗N}) → L(H_A)` trace-preserving completely positive with
`F_e(ρ, D ∘ χ^{⊗N} ∘ E) ≥ 1 − ε` (29), for any real `ε`. Then there are a density operator `ρ'` on
`H_in^{⊗N}` and a trace-preserving completely positive `T : L(H_A) → L(H_in^{⊗N})` with
`F_e(ρ', T ∘ D ∘ χ^{⊗N}) ≥ 1 − 2ε` (30) and `|S(ρ) − S(ρ')| ≤ 2 √(2ε) log₂ dim H_A + 2` (31). -/
theorem theorem_1 {s a b : Type} [Fintype s] [DecidableEq s] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (N : ℕ) (hN : 1 ≤ N) (χ : Op a b) (hχ : IsChannel χ)
    (ρ : Matrix s s ℂ) (hρ : IsDensity ρ) (E : Op s (Fin N → a)) (hE : IsChannel E)
    (D : Op (Fin N → b) s) (hD : IsChannel D) (ε : ℝ)
    (hfid : 1 - ε ≤ entFidelity ρ (D ∘ tensorPow N χ ∘ E)) :
    ∃ (ρ' : Matrix (Fin N → a) (Fin N → a) ℂ) (T : Op s (Fin N → a)),
      IsDensity ρ' ∧ IsChannel T ∧
      1 - 2 * ε ≤ entFidelity ρ' (T ∘ D ∘ tensorPow N χ) ∧
      |entropy ρ - entropy ρ'| ≤ 2 * Real.sqrt (2 * ε) * Real.logb 2 (Fintype.card s) + 2 := by sorry

end QCapNoEncoding
