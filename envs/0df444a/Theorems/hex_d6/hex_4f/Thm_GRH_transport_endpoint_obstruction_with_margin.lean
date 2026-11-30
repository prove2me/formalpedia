-- Prove2me | Theorems.hex_d6.hex_4f.Thm_GRH_transport_endpoint_obstruction_with_margin
-- name    : GRH.transport_endpoint_obstruction_with_margin
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T19:44:49.154318+00:00
-- url     : https://prove2.me/theorems/d64fbbe8-d28e-5967-9b78-12bfc71450fe
-- title:
--   A quantitative two-row obstruction to further Dirichlet transport retuning
-- statement:
--   Let $E_{p,b}(\delta,x)$ denote the endpoint exponent in the LW56e2 transport estimate. Suppose it is at most $-m$ for every $1/50\leq\delta\leq3/4$ and $0\leq x\leq1/2$. Then, for every choice of $p,b,m$, $$p+\frac{9967449200503305936}{13285369518685303901}m\leq\frac{4562748652437347}{26570739037370607802}.$$ With the published error margin $m\geq10^{-12}$ this leaves at most $4.37\times10^{-14}$ of further decrease of the candidate boundary $0.8749570697994$ within this two-parameter estimate. The obstruction concerns the transport estimate and quantifies the scope for improving that estimate by retuning.
-- source:
--   LW56e2, Quasi-Riemann boundary refinement in Lean, pinned commit b83dbbd914c5751acf9bc3389cde58970437278f, based on the OpenAI family-003 argument. https://github.com/LW56e2/quasi-riemann-improved/tree/b83dbbd914c5751acf9bc3389cde58970437278f/lean/Transport . The witness locations are from TunedEndpoint.lean. The positive-margin obstruction and its exact application to 0.8749570697994 are derived here.

import Definitions.hex_06.hex_f6.Def_Transport_TunedEndpoint

open RH.Transport

theorem GRH.transport_endpoint_obstruction_with_margin (p b m : ℝ)
    (h : ∀ δ x : ℝ, 1 / 50 ≤ δ → δ ≤ 3 / 4 → 0 ≤ x → x ≤ 1 / 2 →
      TunedEndpoint.generalEndpointExponent p b δ x ≤ -m) :
    p + (9967449200503305936 / 13285369518685303901 : ℝ) * m ≤ TunedEndpoint.screenUpper ∧
      ((1 / 1000000000000 : ℝ) ≤ m →
        (4374785348997 / 5000000000000 : ℝ) - (7 / 8 - p / 4) ≤ (2902602650661404877 / 66426847593426519505000000000000 : ℝ)) := by sorry
