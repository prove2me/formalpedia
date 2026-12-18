-- Prove2me | Theorems.hex_74.hex_be.Thm_SelectionBiasReg_proposition_4_5
-- name    : SelectionBiasReg.proposition_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:46.351525+00:00
-- url     : https://prove2.me/theorems/74be9123-e26b-5286-94d9-0351328f97ae
-- title:
--   Proposition 4.5 — $d_{TV}(D^\star,\hat D)+d_{D^\star}(\pi^\star,\hat\pi)\le 5\,d_{TV}(C_{\hat\theta},C^\star)$
-- statement:
--   For tuples $\theta^\star=(f^\star,s^\star,D^\star,Q^\star)$ and $\hat\theta=(\hat f,\hat s,\hat D,\hat Q)$, with $\pi^\star=(f^\star,s^\star,Q^\star)$ and $\hat\pi=(\hat f,\hat s,\hat Q)$,
--   $$d_{TV}(D^\star,\hat D)+d_{D^\star}(\pi^\star,\hat\pi)\le 5\,d_{TV}(C_{\hat\theta},C^\star).$$
--
--   Differences from the source:
--   - generalization: stated in the proof of Theorem 4.3 for the ground truth $\theta^\star$ and the selected candidate $\hat\theta$ → any two well-formed tuples; reason: the proof (pp. 22–23) uses only Definition 4; it specializes to the paper's pair
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Proposition 4.5, p. 21

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Proposition 4.5** (Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Proposition 4.5,
p. 21). For tuples `θ⋆ = (f⋆, s⋆, D⋆, Q⋆)` and `θ̂ = (f̂, ŝ, D̂, Q̂)`, with `π⋆ = (f⋆, s⋆, Q⋆)` and
`π̂ = (f̂, ŝ, Q̂)`: `d_TV(D⋆, D̂) + d_{D⋆}(π⋆, π̂) ≤ 5 d_TV(C_θ̂, C⋆)`.

**Formalization Note.** In the paper the proposition is stated inside the proof of Theorem 4.3 for
the ground truth `θ⋆` and the selected candidate `θ̂`; its proof (Step 4, pp. 22–23) uses nothing
about them beyond the standing assumptions of Definition 4, so it is stated for any two
well-formed tuples. The left side is computed in `ℝ≥0∞`. -/
theorem proposition_4_5 {X : Type*} [MeasurableSpace X] (θs θh : Tuple X)
    (hs : θs.WellFormed) (hh : θh.WellFormed) :
    ENNReal.ofReal (tvDist θs.D θh.D) + discrepancy θs.D θs.f θs.s θs.q θh.f θh.s θh.q ≤
      5 * ENNReal.ofReal (tvDist θh.law θs.law) := by sorry

end SelectionBiasReg
