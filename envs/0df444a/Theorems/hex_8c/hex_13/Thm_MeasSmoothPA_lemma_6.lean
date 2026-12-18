-- Prove2me | Theorems.hex_8c.hex_13.Thm_MeasSmoothPA_lemma_6
-- name    : MeasSmoothPA.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:53.566646+00:00
-- url     : https://prove2.me/theorems/8c132753-8118-578f-9ba4-10ef2160c142
-- title:
--   Lemma 6 — data processing of Dual under positive trace-non-increasing maps
-- statement:
--   **Lemma 6 (Data processing).** For any positive and trace-non-increasing map $\mathcal E$, any quantum state $\rho$, any $\sigma\ge0$ and any $\varepsilon\in[0,1)$,
--   $$\mathrm{Dual}(\mathcal E(\rho),\mathcal E(\sigma),\varepsilon)\le\mathrm{Dual}(\rho,\sigma,\varepsilon).\tag{57}$$
--
--   **Formalization Note** $\mathcal E$ is a $\mathbb C$-linear map between operator spaces of possibly different finite dimensions; positive means $X\ge0\Rightarrow\mathcal E(X)\ge0$, trace-non-increasing means $\operatorname{Tr}\mathcal E(X)\le\operatorname{Tr}X$ for $X\ge0$. $\mathcal E(\rho)$ may be subnormalised.
--
--   Differences from the source:
--   - reading: the lemma does not restate ρ, σ, ε → ρ a quantum state, σ ≥ 0, ε ∈ [0, 1); reason: Lemmas 3-6 are the steps of the proof of Theorem 2 (p. 14: 'The proof of this result will proceed step by step through a series of lemmas'), whose hypotheses these are
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Lemma 6, p. 17

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_eb.hex_1e.Def_MeasSmoothPA_Bures

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Lemma 6** (Data processing; Regula–Tomamichel, arXiv:2603.04493v5, Lemma 6, p. 17). For any
positive and trace-non-increasing linear map `ℰ` (between operator spaces of possibly different
finite dimensions), any quantum state `ρ`, any `σ ≥ 0` and any `ε ∈ [0, 1)`:
`Dual(ℰ(ρ), ℰ(σ), ε) ≤ Dual(ρ, σ, ε)`. -/
theorem lemma_6 {d d' : Type*} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (hpos : IsPositiveMap Φ)
    (htr : IsTraceNonincreasing Φ) (ρ σ : Matrix d d ℂ) (hρ : IsState ρ) (hσ : σ.PosSemidef)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    dual (Φ ρ) (Φ σ) ε ≤ dual ρ σ ε := by sorry

end MeasSmoothPA
