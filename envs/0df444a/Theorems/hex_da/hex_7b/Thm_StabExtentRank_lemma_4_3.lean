-- Prove2me | Theorems.hex_da.hex_7b.Thm_StabExtentRank_lemma_4_3
-- name    : StabExtentRank.lemma_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:20.79569+00:00
-- url     : https://prove2.me/theorems/da7bd7ae-f628-550c-ba9e-c7a99c59c02f
-- title:
--   Lemma 4.3 — one measurement loses at most one ebit
-- statement:
--   Let $g$ be a signed Hermitian Pauli on $2n$ qubits, $Q=(I-g)/2$, and $|s\rangle$ a normalized stabilizer state with $Q|s\rangle\ne0$. Then $Q|s\rangle/\|Q|s\rangle\|$ is a normalized stabilizer state and
--   $$a\!\left(\frac{Q|s\rangle}{\|Q|s\rangle\|}\right)\le a(|s\rangle)+1.$$
--
--   This controls the entanglement lost when a block is eliminated by Pauli projections.
--
--   Differences from the source:
--   - reading: the deficit of Q|s⟩/‖Q|s⟩‖ (defined for normalized stabilizer states) → the conclusion also states that Q|s⟩/‖Q|s⟩‖ is a normalized stabilizer state; reason: the deficit is defined only for stabilizer states; the paper obtains this from Lemma 2.9
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma 4.3, p. 15

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_97.hex_90.Def_StabExtentRank_Choi

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 4.3 (One measurement loses at most one ebit; arXiv:2610.06819v1, p. 15). Let `g` be a
signed Hermitian Pauli on `2n` qubits, `Q = (I - g)/2`, and `s` a normalized stabilizer state with
`Q s ≠ 0`. Then `Q s / ‖Q s‖` is a normalized stabilizer state (Lemma 2.9) and
`a(Q s / ‖Q s‖) ≤ a(s) + 1`. -/
theorem lemma_4_3 {n : ℕ} (g : Op (n + n)) (hg : IsSignedPauli g) (s : QState (n + n))
    (hs : IsStabilizerState s) (hQ : pauliProj g *ᵥ s ≠ 0) :
    IsStabilizerState (((vnorm (pauliProj g *ᵥ s))⁻¹ : ℝ) • (pauliProj g *ᵥ s)) ∧
      deficit (((vnorm (pauliProj g *ᵥ s))⁻¹ : ℝ) • (pauliProj g *ᵥ s)) ≤ deficit s + 1 := by sorry

end StabExtentRank
