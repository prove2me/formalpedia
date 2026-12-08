-- Prove2me | Theorems.hex_a3.hex_5b.Thm_MeloNoisyFermion_a8_witness
-- name    : MeloNoisyFermion.a8_witness
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:04.681481+00:00
-- url     : https://prove2.me/theorems/a35b27cc-6944-564e-88ab-2076748a1e7d
-- title:
--   $|a_8\rangle$ has null correlation matrix, and $\operatorname{Tr}W\varrho_{a_8}(p)=1-15p/16$ for $W=|a_8\rangle\langle a_8|$ (p. 13)
-- statement:
--   For $|a_8\rangle\langle a_8|$ of Eq. (22): $\operatorname{Tr}(c_ic_j|a_8\rangle\langle a_8|)=0$ for all $i\ne j$, i.e. the correlation matrix of $|a_8\rangle$ is the null matrix; and for every $p\in[0,1]$, $\operatorname{Tr}(W\varrho_{a_8}(p))=1-\frac{15p}{16}$ with $W=|a_8\rangle\langle a_8|$.
--
--   Differences from the source:
--   - reading: "for all Majorana operators ci, cj, Tr cicj|a8⟩⟨a8| = 0" → ∀ i ≠ j, Tr(c_i c_j |a8⟩⟨a8|) = 0, together with corrMatrix |a8⟩⟨a8| = 0; reason: for i = j, c_i² = I gives trace 1; the paper's gloss "the correlation matrix of |a8⟩ is the null matrix" fixes i ≠ j
--   - reading: "TrWϱa8(p) = 1 − 15p/16" for the state ϱ_a8(p) of Eq. (21), defined for 0 ≤ p ≤ 1 → the identity is stated for 0 ≤ p ≤ 1; reason: Eq. (21) restricts p to [0, 1]; the whole source range is covered
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Null correlation matrix of |a8⟩ and Tr W ϱ_a8(p) (p. 13), p. 13

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic
import Definitions.hex_82.hex_3a.Def_MeloNoisyFermion_A8

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- arXiv:1208.5334v3, p. 13: the correlation matrix of `|a8⟩` is null
(`Tr c_i c_j |a8⟩⟨a8| = 0` for all `i ≠ j`), and `Tr W ρ_a8(p) = 1 − 15p/16` for `W = |a8⟩⟨a8|`. -/
theorem a8_witness :
    (∀ i j : Fin 8, i ≠ j → (mj i * mj j * a8proj).trace = 0) ∧ corrMatrix a8proj = 0 ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 → (a8proj * rhoA8 p).trace = ((1 - 15 * p / 16 : ℝ) : ℂ) := by sorry

end MeloNoisyFermion
