-- Prove2me | Theorems.hex_ba.hex_72.Thm_ChanTomoPT_lemma_4_2
-- name    : ChanTomoPT.lemma_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:16.575506+00:00
-- url     : https://prove2.me/theorems/ba72a9bd-84e5-5778-9fef-1cfc2b040772
-- title:
--   Lemma 4.2 — |γ_S⟩⟨γ_S| and Γ_S are probabilistic n-combs
-- statement:
--   In the Type I construction, for every $S\subseteq[n]$, $|\gamma_S\rangle\langle\gamma_S|$ and $\Gamma_S$ are probabilistic $n$-combs on $(H_{A,1},H_{B,1},\dots,H_{A,n},H_{B,n})$.
--
--   Differences from the source:
--   - reading: Section 4.1.1 standing assumptions → D ≥ d ≥ 2, ε ∈ (0, 1/2) as hypotheses; reason: trap 19: section assumptions are binders
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 4.2, p. 30

import Mathlib
import Definitions.hex_d0.hex_79.Def_ChanTomoPT_TypeI

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 4.2** (arXiv:2604.17369v2, Lemma 4.2, p. 30). In the Type I construction (§4.1.1:
`D ≥ d ≥ 2`, `ε ∈ (0, 1/2)`, `d′ = 2⌊d/2⌋`), for every `S ⊆ [n]` the operators `|γ_S⟩⟨γ_S|`
(Eq. (30)) and `Γ_S` (Eq. (31)) are probabilistic `n`-combs on
`(H_{A,1}, H_{B,1}, …, H_{A,n}, H_{B,n})`, `H_{A,j} = ℂ^d`, `H_{B,j} = ℂ^D`. -/
theorem lemma_4_2 (d D n : ℕ) (hd : 2 ≤ d) (hdD : d ≤ D) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (S : Finset (Fin n)) :
    IsProbComb (fun _ => d) (fun _ => D) n (outerVec (gammaS d D n ε S)) ∧
      IsProbComb (fun _ => d) (fun _ => D) n (GammaS d D n ε S) := by sorry

end ChanTomoPT
