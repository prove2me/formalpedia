-- Prove2me | Theorems.hex_93.hex_75.Thm_WernerNondistill_lemma_3_2
-- name    : WernerNondistill.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:45:37.181646+00:00
-- url     : https://prove2.me/theorems/93755461-dd9f-5978-9119-398b8f118bd4
-- title:
--   Lemma 3.2 — marginal contraction $\langle\delta,(\rho_{JQ}\otimes I_{J^c})\delta\rangle=\frac12\|\mathrm{Tr}_JC\|_2^2$
-- statement:
--   Let $k\ge1$, $U_1,\dots,U_k$ finite-dimensional, $e_1,e_2$ orthonormal in $U_1\otimes\cdots\otimes U_k$ and $d_1,d_2$ arbitrary; set $C=\sum_r|e_r\rangle\langle d_r|$, $\psi=\frac1{\sqrt2}\sum_re_r\otimes q_r$, $\delta=\sum_rd_r\otimes q_r$ (25). Then for every $J\subseteq[k]$
--   $$\langle\delta,(\rho_{JQ}\otimes I_{J^c})\delta\rangle=\tfrac12\|\mathrm{Tr}_JC\|_2^2 .$$
--
--   Differences from the source:
--   - encoding: vectors in U1 ⊗ ⋯ ⊗ Uk ⊗ ℂ², q_r the standard basis → functions on configurations × Fin 2; ⟨δ, Mδ⟩ = star δ ⬝ᵥ (M *ᵥ δ) as a complex number; reason: same objects in the fixed bases
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Lemma 3.2, p. 6

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm
import Definitions.hex_33.hex_9c.Def_WernerNondistill_QubitMarginal

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Lemma 3.2, p. 6: "(Marginal contraction). Let `e1, e2` be orthonormal in `U1 ⊗ ⋯ ⊗ Uk`, let
`d1, d2` be arbitrary, and set `C = ∑_{r=1}^2 |e_r⟩⟨d_r|`, `ψ = (1/√2) ∑_r e_r ⊗ q_r`,
`δ = ∑_r d_r ⊗ q_r` (25). Then, for every `J ⊆ [k]`, `⟨δ, (ρ_JQ ⊗ I_{J^c})δ⟩ = ½ ‖Tr_J C‖₂²` (26)."

Section 3.2 fixes `k ≥ 1`; `U_i = ℂ^{ι i}`.
-/

open Matrix

namespace WernerNondistill

/-- **Lemma 3.2** (marginal contraction). For `C, ψ, δ` built from an orthonormal pair `e` and
arbitrary `d` as in (25), and every `J ⊆ [k]`, `⟨δ, (ρ_JQ ⊗ I_{J^c}) δ⟩ = ½ ‖Tr_J C‖₂²`. -/
theorem lemma_3_2 (k : ℕ) (hk : 1 ≤ k) {ι : Fin k → Type} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (e d : Fin 2 → (∀ i, ι i) → ℂ) (he : IsOrthonormalPair e)
    (J : Finset (Fin k)) :
    star (contrDelta d) ⬝ᵥ (margEmbed J (contrPsi e) *ᵥ contrDelta d) =
      ((1 / 2 * frobSq (ptraceJ J (contrC e d)) : ℝ) : ℂ) := by sorry

end WernerNondistill
