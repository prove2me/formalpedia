-- Prove2me | Theorems.hex_a3.hex_21.Thm_ChanTomoPT_lemma_4_5
-- name    : ChanTomoPT.lemma_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:49:43.069496+00:00
-- url     : https://prove2.me/theorems/a321ed9b-5efe-5c69-bf3b-5c5e3e48e926
-- title:
--   Lemma 4.5 — |γ_i⟩⟨γ_i| and Γ_i are probabilistic n-combs
-- statement:
--   In the Type II construction, for every $i\in\{0,\dots,n\}$, $|\gamma_i\rangle\langle\gamma_i|$ and $\Gamma_i$ are probabilistic $n$-combs.
--
--   Differences from the source:
--   - reading: Section 4.2.1 standing assumptions → D > d, ε ∈ (0, 1/2), positive integer d′ ≤ min{d, D − d} as hypotheses; reason: trap 19: section assumptions are binders
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 4.5, p. 34

import Mathlib
import Definitions.hex_e7.hex_43.Def_ChanTomoPT_TypeII

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 4.5** (arXiv:2604.17369v2, Lemma 4.5, p. 34). In the Type II construction (§4.2.1:
`D > d`, `ε ∈ (0, 1/2)`, a positive integer `d′ ≤ min{d, D − d}`), for every `i ∈ {0, …, n}` the
operators `|γ_i⟩⟨γ_i|` (Eq. (42)) and `Γ_i` (Eq. (43)) are probabilistic `n`-combs on
`(H_{A,1}, H_{B,1}, …, H_{A,n}, H_{B,n})`, `H_{A,j} = ℂ^d`, `H_{B,j} = ℂ^D`. -/
theorem lemma_4_5 (d D d' n : ℕ) (hdD : d < D) (hd'0 : 0 < d') (hd'1 : d' ≤ d) (hd'2 : d' ≤ D - d)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (i : ℕ) (hi : i ≤ n) :
    IsProbComb (fun _ => d) (fun _ => D) n (outerVec (gammaII d D d' n ε i)) ∧
      IsProbComb (fun _ => d) (fun _ => D) n (GammaII d D d' n ε i) := by sorry

end ChanTomoPT
