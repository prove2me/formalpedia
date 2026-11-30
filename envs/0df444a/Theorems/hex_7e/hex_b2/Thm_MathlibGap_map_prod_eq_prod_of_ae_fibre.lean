-- Prove2me | Theorems.hex_7e.hex_b2.Thm_MathlibGap_map_prod_eq_prod_of_ae_fibre
-- name    : MathlibGap.map_prod_eq_prod_of_ae_fibre
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-28T18:09:16.459445+00:00
-- url     : https://prove2.me/theorems/7eb240bd-fcf8-5a7d-9332-a631079b22fb
-- title:
--   Fibrewise product laws integrate to a product law
-- statement:
--   Let $\mu$, $\nu$ and $W$ be finite measures, and let $f$ and $g$ be measurable functions on the product of the first two spaces. Suppose that for $\nu$-almost every $b$, the law of $(f(\cdot,b), g(\cdot,b))$ under $\mu$ is $W \otimes \mathrm{law}_\mu(g(\cdot,b))$. Then
--
--   $$
--   (\mu \otimes \nu)\circ (f,g)^{-1} = W \otimes \big((\mu \otimes \nu)\circ g^{-1}\big).
--   $$

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace MathlibGap

theorem map_prod_eq_prod_of_ae_fibre {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (W : Measure γ) [IsFiniteMeasure W] {f : α × β → γ} {g : α × β → δ}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ b ∂ν, μ.map (fun a => (f (a, b), g (a, b))) = W.prod (μ.map (fun a => g (a, b)))) :
    (μ.prod ν).map (fun p => (f p, g p)) = W.prod ((μ.prod ν).map g) := by sorry

end MathlibGap
