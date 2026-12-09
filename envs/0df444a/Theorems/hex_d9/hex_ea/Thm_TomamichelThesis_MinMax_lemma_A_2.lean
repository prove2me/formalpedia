-- Prove2me | Theorems.hex_d9.hex_ea.Thm_TomamichelThesis_MinMax_lemma_A_2
-- name    : TomamichelThesis.MinMax.lemma_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T14:32:46.272556+00:00
-- url     : https://prove2.me/theorems/d9ea1bd1-f94e-5e55-8b93-e80cb48992d1
-- title:
--   Lemma A.2 — $M\le\dim\{\mathcal H'\}\,\operatorname{tr}_{\mathcal H'}(M)\otimes 1_{\mathcal H'}$
-- statement:
--   Let $M\in\mathcal P(\mathcal H\otimes\mathcal H')$. Then
--   $$M\le\dim\{\mathcal H'\}\,\operatorname{tr}_{\mathcal H'}(M)\otimes 1_{\mathcal H'}.$$
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces $\mathcal H_A,\mathcal H_B$ and operators on them → `Matrix a a ℂ` for finite index types, bipartite index `a × b` (Kronecker order), partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`, operator inequality $X\le Y$ as `(Y - X).PosSemidef`; reason: Lean convention; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Lemma A.2, p. 154

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_dd.hex_1e.Def_TomamichelThesis_MinMax_Operators
import Definitions.hex_eb.hex_e4.Def_TomamichelThesis_MinMax_Entropies

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.MinMax

/-- **Lemma A.2**, arXiv:1203.2142v2, p. 154. Let `M ∈ P(H ⊗ H')`. Then
`M ≤ dim{H'} tr_{H'}(M) ⊗ 1_{H'}`. -/
theorem lemma_A_2 {h h' : Type} [Fintype h] [Fintype h'] [DecidableEq h] [DecidableEq h']
    (M : Matrix (h × h') (h × h') ℂ) (hM : M.PosSemidef) :
    (((Fintype.card h' : ℕ) : ℂ) • (WildeQIT.partialTraceRight M ⊗ₖ (1 : Matrix h' h' ℂ)) -
      M).PosSemidef := by sorry

end TomamichelThesis.MinMax
