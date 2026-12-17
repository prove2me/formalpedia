-- Prove2me | Theorems.hex_5b.hex_93.Thm_MultiunitProphetEVT_gumbel_mean_finite
-- name    : MultiunitProphetEVT.gumbel_mean_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:23:03.126822+00:00
-- url     : https://prove2.me/theorems/5b935ed2-12c5-5979-991d-b9a34581ca36
-- title:
--   Gumbel domain: finite mean
-- statement:
--   Let $X\ge0$ have distribution $F$ over $\mathbb R_+$, and suppose $F$ satisfies the extreme value condition with $\gamma=0$ (Gumbel domain). Then $X$ has a finite mean:
--
--   $$\mathbb E[X]=\int_0^\infty\bar F(u)\,du<\infty .$$
--
--   Theorem 4.4 assumes a finite mean explicitly; in the Gumbel domain it is automatic, because the tail is rapidly varying or the end-point is finite. It is needed to apply the value recursions of Lemmas 6.2 and 6.6 in the proofs of Propositions 6.5 and 6.9.
--
--   **Formalization Note.** "Over $\mathbb R_+$" is `μ (Iio 0) = 0`. A finite mean is `Integrable (fun x => x) μ`.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, proofs of Propositions 6.5 and 6.9, pp. A16, A20 (PDF 35, 39), which use Lemmas 6.2 and 6.6 (finite mean) for F ∈ D_0; Lemma 6.2, p. 12 (PDF 12), and its proof (eq. (57), p. A13), which uses E[(X−τ)⁺] < ∞; Theorem 4.4, p. 9: 'F ... over R+ with finite mean'.

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem gumbel_mean_finite (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 0)) :
    Integrable (fun x : ℝ => x) μ := by sorry

end MultiunitProphetEVT
