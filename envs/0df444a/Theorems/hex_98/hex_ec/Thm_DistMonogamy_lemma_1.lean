-- Prove2me | Theorems.hex_98.hex_ec.Thm_DistMonogamy_lemma_1
-- name    : DistMonogamy.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:09.101592+00:00
-- url     : https://prove2.me/theorems/98ec64cf-3a0d-5c48-ab35-d8116835eedd
-- title:
--   Lemma 1: $\lim_{\mu\to0}\vartheta_\mu(G)=\vartheta(G)$
-- statement:
--   For every finite graph $G$, $\displaystyle\lim_{\mu\to0^+}\vartheta_\mu(G)=\vartheta(G)$, where $\vartheta(G)=\vartheta_0(G)$ is the Lovász theta function.
--
--   Differences from the source:
--   - encoding: lim_{µ→0} → Tendsto in the filter 𝓝[≥] 0; reason: ϑ_µ is defined for µ ≥ 0 (µ bounds an absolute value); the paper's proof takes µ_m → 0 with µ_m ≥ 0
--   - encoding: ϑ_µ := max of Eq. (2) → theta = sSup of the set of values of Eq. (2); reason: the set is nonempty and bounded by |V|, so the supremum is the max whenever the max exists (Lemma 13 states the attainment)
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Lemma 1, p. 2

import Mathlib
import Definitions.hex_cd.hex_8c.Def_DistMonogamy_Theta

set_option autoImplicit false

open Filter Topology

namespace DistMonogamy

/-- Lemma 1, arXiv:2607.08591v2, p. 2. For every finite graph `G`,
`lim_{µ → 0} ϑ_µ(G) = ϑ(G)`, where `ϑ(G) = ϑ_0(G)` is the Lovász theta function
(the limit is taken over `µ ≥ 0`). -/
theorem lemma_1 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Tendsto (fun μ => theta G μ) (𝓝[≥] 0) (𝓝 (theta G 0)) := by sorry

end DistMonogamy
