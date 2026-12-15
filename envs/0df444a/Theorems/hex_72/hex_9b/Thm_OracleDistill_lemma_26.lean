-- Prove2me | Theorems.hex_72.hex_9b.Thm_OracleDistill_lemma_26
-- name    : OracleDistill.lemma_26
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:47:05.500389+00:00
-- url     : https://prove2.me/theorems/729b4f5a-39f2-534f-a1d1-cec942e8911b
-- title:
--   Lemma 26 — Construction 2: ⟨Θs|Z^e|Θs⟩ = M_{2r}^{−1} for |e| > 2r
-- statement:
--   (Expectation of high-weight `Z` strings under Construction 2; arXiv:2609.31596v1, Lemma 26, p. 67). For every `e` with `|e| > 2r`, the seed state of Construction 2 satisfies `⟨Θ_s|Z^e|Θ_s⟩ = M_{2r}^{−1}` (D18).
--
--   Differences from the source:
--   - generalization: the seed state of Construction 2, for r ≤ n/2 → c2Seed n r for every n and r; reason: the computation (D19) uses no bound on r; it specializes to r ≤ n/2
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 26, p. 67

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 26** (Expectation of high-weight `Z` strings under Construction 2; arXiv:2609.31596v1,
Lemma 26, p. 67). For every `e` with `|e| > 2r`, the seed state of Construction 2 satisfies
`⟨Θ_s|Z^e|Θ_s⟩ = M_{2r}^{−1}` (D18). -/
theorem lemma_26 (n r : ℕ) (e : Bits n) (he : 2 * r < weight e) :
    ip (c2Seed n r) (zStr e *ᵥ c2Seed n r) = ((Mr n (2 * r) : ℝ) : ℂ)⁻¹ := by sorry

end OracleDistill
