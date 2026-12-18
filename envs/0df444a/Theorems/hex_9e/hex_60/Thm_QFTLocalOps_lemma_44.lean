-- Prove2me | Theorems.hex_9e.hex_60.Thm_QFTLocalOps_lemma_44
-- name    : QFTLocalOps.lemma_44
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:43.333658+00:00
-- url     : https://prove2.me/theorems/9e608502-ff7f-545d-9967-6aea54304452
-- title:
--   Lemma 44 (corrected: bounded nets) — a strong$^*$-convergent bounded net has a strong$^*$-convergent sequence
-- statement:
--   Let $(c_\alpha)_\alpha$ be a net, indexed by a nonempty directed set, of bounded operators on a separable Hilbert space with $\sup_\alpha\|c_\alpha\|<\infty$, $\text{s-lim}\,c_\alpha=c$ and $\text{s-lim}\,c_\alpha^*=c^*$. Then there are indices $\alpha_j$ ($j\in\mathbb N$) with $\text{s-lim}_j\,c_{\alpha_j}=c$ and $\text{s-lim}_j\,c_{\alpha_j}^*=c^*$.
--
--   Used in Appendix B to pass from Kaplansky-density nets to sequences.
--
--   Differences from the source:
--   - correction: an arbitrary net → a uniformly bounded net (sup_α ‖c_α‖ < ∞); reason: without the bound the statement is false: the net c_F = (|F|+1)·P_{e(F)} over finite subsets F of H (DISPROOF.md) converges strongly* to 0 while no sequence of its members does; the paper applies the lemma only to bounded nets (Kaplansky density)
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 41, Lemma 44

import Mathlib
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl

open Filter

namespace QFTLocalOps

/-- arXiv:2607.12976v2, Lemma 44, p. 41, corrected to bounded nets. Let `(c_α)_α` be a net (indexed
by a nonempty directed set) of bounded operators on a separable Hilbert space `H`, uniformly
bounded in norm, such that `s-lim c_α = c` and `s-lim c_α^* = c^*` for some `c ∈ B(H)`. Then there
is a sequence `(c_{α_j})_{j ∈ ℕ}` taken from the net with `s-lim_j c_{α_j} = c` and
`s-lim_j c_{α_j}^* = c^*`. (Without the uniform bound the statement is false: see DISPROOF.md.) -/
theorem lemma_44 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)]
    [Nonempty ι] (c : ι → H →L[ℂ] H) (c₀ : H →L[ℂ] H) (hbdd : ∃ B : ℝ, ∀ α, ‖c α‖ ≤ B)
    (hc : StrongTendsto c atTop c₀) (hcstar : StrongTendsto (fun α => star (c α)) atTop (star c₀)) :
    ∃ α : ℕ → ι, StrongTendsto (fun j => c (α j)) atTop c₀ ∧
      StrongTendsto (fun j => star (c (α j))) atTop (star c₀) := by sorry

end QFTLocalOps
