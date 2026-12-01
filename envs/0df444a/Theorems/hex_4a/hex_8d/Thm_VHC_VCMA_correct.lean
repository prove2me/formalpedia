-- Prove2me | Theorems.hex_4a.hex_8d.Thm_VHC_VCMA_correct
-- name    : VHC.VCMA.correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T20:27:39.644502+00:00
-- url     : https://prove2.me/theorems/4a8d4f77-d61e-5f5c-a6af-d98d3f892c63
-- title:
--   Correctness of the QSAT$_2$ to Vertex-Cover-Member-Add construction
-- statement:
--   For every DNF formula $\varphi(x,y)$, $$\exists x\,\forall y\;\varphi(x,y) \iff \texttt{inst}(\varphi) \in \text{Vertex-Cover-Member-Add},$$ where $\texttt{inst}(\varphi)$ is the graph of the definition `VHC_VCMA`: adding at most $n$ of the vertices $p_{i,b}$ can put $\hat v$ into some minimum vertex cover exactly when the formula is true.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover, Narváez, Very Hard Electoral Control Problems, AAAI 2019, https://arxiv.org/abs/1811.05438, Section 3, Theorem 3 (Vertex-Cover-Member-Add is Σ2p-complete) and its proof

import Definitions.hex_52.hex_31.Def_VHC_VCMA

namespace VHC.VCMA
open BudgetCoreExchange

/-- Correctness of the QSAT₂ → Vertex-Cover-Member-Add construction. -/
theorem correct (ϕ : DNF) : ϕ.QTrue ↔ VCMemberAdd (inst ϕ) := by sorry

end VHC.VCMA
