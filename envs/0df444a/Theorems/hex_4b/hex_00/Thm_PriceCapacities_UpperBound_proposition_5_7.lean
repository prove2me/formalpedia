-- Prove2me | Theorems.hex_4b.hex_00.Thm_PriceCapacities_UpperBound_proposition_5_7
-- name    : PriceCapacities.UpperBound.proposition_5_7
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:03:56.057647+00:00
-- url     : https://prove2.me/theorems/4b000cdb-3217-56da-b22c-e3deeca49f25
-- title:
--   Proposition 5.7 — Dyadic Dudley bound for squared Rademacher suprema
-- statement:
--   For $V\subseteq\mathbb R^N$ in a ball of radius $R>0$ centered at zero and finite $R2^{-j}$-nets $A_j$ at every level, there is a universal $C$ such that at every cutoff $L$, $$\mathbb E_\sigma\sup_{v\in V}|\langle\sigma,v\rangle|^2\le C\left[N(R2^{-L})^2+\left(\sum_{j=0}^L R2^{-j}\sqrt{\log(2|A_j|)}\right)^2\right].$$ The signs are independent and uniform.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets, Proposition 5.7, dyadic formulation. https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/8b06a8828641f2f764dd8476ae5be2dea3b0a3be/CapacitatedCoresetsUpperBounds/Cited.lean#L42

import Definitions.hex_68.hex_75.Def_PriceCapacities_UpperBound_Foundations
open CapCoreset

namespace PriceCapacities.UpperBound

theorem proposition_5_7 : DudleyInequality := by sorry

end PriceCapacities.UpperBound
