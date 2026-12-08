-- Prove2me | Theorems.hex_ad.hex_83.Thm_QCloneFan_locc_discrimination
-- name    : QCloneFan.locc_discrimination
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:44.432763+00:00
-- url     : https://prove2.me/theorems/ad83c27f-b693-5c7c-baec-691356258ce7
-- title:
--   Sec. VI.B — (257) and LOCC discrimination of the states (σ_z^j ⊗ I)|Φ⁺⟩ (corrected: (257) at d = 2 only for α = 0)
-- statement:
--   For prime `d`, with `σ_x|k⟩ = |k+1⟩`, `σ_z|k⟩ = ω^k|k⟩` and the generalized Hadamards (256) `(H_α)_{jk} = d^{-1/2} ω^{−jk} ω^{−α s_k}`, `s_k = k + … + (d−1)`: (i) every `H_α` is unitary, and (257) `H_α σ_x^m σ_z^n H_α† = c σ_x^{mα+n} σ_z^{−m}` with `|c| = 1`, for every `m, n` and every `α` when `d` is odd, and for `α = 0` when `d = 2` (for `d = 2`, `α = 1` it fails); (ii) the maximally entangled states `|Ψ_j⟩ = (σ_z^j ⊗ I)|Φ⁺⟩` (254)-(255) are perfectly distinguished by local unitaries followed by local computational-basis measurements: after some `V_A ⊗ V_B`, every outcome `(a, b)` of positive probability has `a − b ≡ j (mod d)`.
--
--   Differences from the source:
--   - correction: (257) for prime d → for odd prime d every α; for d = 2 only α = 0; reason: for d = 2, α = 1: H₁σ_xH₁† = σ_z is not a phase times σ_xσ_z (companion eq_257_d2_false); the discrimination only uses α = 0
--   - reading: "up to an unimportant factor"; (257) "up to phase" → H_α normalized by d^{-1/2}; (257) with a unimodular c; reason: makes H_α unitary; the phase is the one the text drops
--   - reading: "distinguished by LOCC" → local unitaries followed by local computational-basis measurements, every outcome (a, b) of positive probability has a − b ≡ j; reason: the protocol the text describes (σ_x^j ⊗ I)Σ|kk⟩ = Σ|k+j, k⟩
--   - correction: (255) U_j = Σ_{j=0}^{D−1} ω^{jk}|k⟩⟨k| and N states → U_j = Σ_k ω^{jk}|k⟩⟨k| = σ_z^j, d states; reason: typos of the summation index and of N, D for d
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. VI.B (LOCC discrimination of {|Ψj⟩}), p. 57

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. VI.B, LOCC discrimination** (arXiv:1301.2956v4, p. 57), corrected at `d = 2`. For prime
`d`, with `σ_x|k⟩ = |k+1⟩`, `σ_z|k⟩ = ω^k|k⟩` and the generalized Hadamards (256)
`(H_α)_{jk} = d^{-1/2} ω^{−jk} ω^{−α s_k}`, `s_k = k + … + (d−1)`: (i) every `H_α` is unitary, and
(257) `H_α σ_x^m σ_z^n H_α† = c σ_x^{mα+n} σ_z^{−m}` with `|c| = 1`, for every `m, n` and every `α`
when `d` is odd, and for `α = 0` when `d = 2` (for `d = 2`, `α = 1` it fails); (ii) the maximally
entangled states `|Ψ_j⟩ = (σ_z^j ⊗ I)|Φ⁺⟩` (254)-(255) are perfectly distinguished by local unitaries
followed by local computational-basis measurements: after some `V_A ⊗ V_B`, every outcome `(a, b)`
of positive probability has `a − b ≡ j (mod d)`. -/
theorem locc_discrimination (d : ℕ) (hd : d.Prime) :
    haveI : NeZero d := ⟨hd.ne_zero⟩
    let s : Fin d → ℕ := fun k => ∑ i ∈ Finset.Ico (k : ℕ) d, i
    let H : Fin d → Matrix (Fin d) (Fin d) ℂ := fun α => Matrix.of fun j k =>
      omega d ^ (-((j : ℤ) * (k : ℤ))) * omega d ^ (-((α : ℤ) * (s k : ℤ))) / Real.sqrt d
    (∀ α : Fin d, H α ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
    (∀ α m n : Fin d, (Odd d ∨ α = 0) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ H α * gpauli d m n * (H α)ᴴ = c • gpauli d (m * α + n) (-m)) ∧
    (∃ VA VB : Matrix (Fin d) (Fin d) ℂ, VA ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      VB ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      ∀ j a b : Fin d,
        ((VA ⊗ₖ VB) *ᵥ ((gpauli d 0 j ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ bell d 0 0)) (a, b) ≠ 0 →
          a - b = j) := by sorry

end QCloneFan
