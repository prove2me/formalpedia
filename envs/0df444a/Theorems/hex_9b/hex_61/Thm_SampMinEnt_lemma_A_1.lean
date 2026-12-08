-- Prove2me | Theorems.hex_9b.hex_61.Thm_SampMinEnt_lemma_A_1
-- name    : SampMinEnt.lemma_A_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:13:15.203421+00:00
-- url     : https://prove2.me/theorems/9b6181fb-2da9-523d-bc5b-cae4581af387
-- title:
--   Lemma A.1, p. 45 — $h^{2\varepsilon+\delta}_{\min}(A|B)_\rho\ge H^\delta_{\min}(A|B)_\rho-2\log\frac1\varepsilon$
-- statement:
--   For a subnormalised $\rho_{AB}$, $\varepsilon>0$ and $\delta\ge0$: $h^{2\varepsilon+\delta}_{\min}(A|B)_\rho\ge H^\delta_{\min}(A|B)_\rho-2\log\frac1\varepsilon$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: ε, δ ≥ 0 ((63), p. 40) → ε > 0, δ ≥ 0; reason: at ε = 0 the paper's 2 log 1/ε is +∞ and (66) is empty; Lean's log(1/0) = 0 would turn it into a different claim
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma A.1, p. 45 (PDF 45)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Lemma A.1, p. 45: "Let ρ_AB be a subnormalised state. We have
h^{2ε+δ}_min(A|B)_ρ ≥ H^δ_min(A|B)_ρ − 2 log 1/ε. (66)" (63), p. 40: "for all ε, δ ≥ 0".
At ε = 0 the paper's 2 log 1/ε is +∞ and (66) is empty; ε > 0 is assumed.
-/

namespace SampMinEnt

/-- Lemma A.1 for `ε > 0`, `δ ≥ 0`. -/
theorem lemma_A_1 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : IsSubnormalized ρ) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 ≤ δ) :
    HminSmooth δ ρ - ((2 * Real.logb 2 (1 / ε) : ℝ) : EReal) ≤ hminSmooth (2 * ε + δ) ρ := by sorry

end SampMinEnt
