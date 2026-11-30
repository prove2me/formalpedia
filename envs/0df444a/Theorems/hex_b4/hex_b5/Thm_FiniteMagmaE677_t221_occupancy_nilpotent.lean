-- Prove2me | Theorems.hex_b4.hex_b5.Thm_FiniteMagmaE677_t221_occupancy_nilpotent
-- name    : FiniteMagmaE677.t221_occupancy_nilpotent
-- status  : Open
-- author  : @omegaestable
-- created : 2026-11-29T01:40:16.50441+00:00
-- url     : https://prove2.me/theorems/b4b5d0f7-3935-498d-8eb3-7f9403458ce7
-- title:
--   T221 — A nilpotent occupancy-matrix obstruction
-- statement:
--   There exists an idempotent E677 magma on $275$ elements whose occupancy matrix
--
--   $$N_{x,z}=|\{a:a*x=z\}|$$
--
--   has real vectors $f,g,h$ with $f\ne0$, $Nf=0$, $N^{\mathsf T}f=250g\ne0$, $Ng=2f$, and $Nh=250g$. Thus the universal inclusion $\ker N\subseteq\ker N^{\mathsf T}$ and the universal equality $\operatorname{rank}(N^2)=\operatorname{rank}(N)$ are false even for idempotent E677 magmas.
-- source:
--   T221, theory/07-limits-and-refutations/OCCUPANCY_NILPOTENT_COUNTEREXAMPLE.md, Sections 1–3, 2026-11-10.

import Definitions.hex_28.hex_99.Def_E677TheoremSeries

set_option autoImplicit false

theorem FiniteMagmaE677.t221_occupancy_nilpotent :
    E677TheoremSeries.T221Conclusion := by sorry
