-- Prove2me | Theorems.hex_a2.hex_1a.Thm_PrivCapNonAdd_erasure_zero
-- name    : PrivCapNonAdd.erasure_zero
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:21.082667+00:00
-- url     : https://prove2.me/theorems/a21a306d-3343-5ad7-b590-430b82915645
-- title:
--   $P(\mathcal A)=Q(\mathcal A)=0$ for the 50% erasure channel (p. 3)
-- statement:
--   For every $c\ge1$, the 50% erasure channel $\mathcal A$ of input dimension $c$ has private capacity $P(\mathcal A)=0$ and quantum capacity $Q(\mathcal A)=0$, with $P$ and $Q$ the regularized formulas (3)–(4).
--
--   Differences from the source:
--   - reading: the 50% erasure channel A of input dimension c (output: C and the erasure flag D) → erasure c c0: ρ ↦ ½ ρ ⊗ |0⟩⟨0|_D + ½ |c0⟩⟨c0|_C ⊗ |1⟩⟨1|_D, output C ⊗ D with D = ℂ^2; reason: the paper names the quantum output C and the flag D (p. 3); the usual (c+1)-dimensional erasure output is isometric to this one, with the same capacities
--   - generalization: a fixed erased state → every erased state c0 ∈ C (a computational basis vector); reason: the paper's choice |0⟩ is one instance; the statement holds for each choice
--   - encoding: max over finite ensembles {p_i, ρ_i} (χ, P^(1)) or over states ρ (Q^(1), Q_E) → sSup of the set of attained values (sSup of a nonempty set bounded above by log2 of the output dimension); reason: the maximum, where attained, is the supremum; no default value of sSup enters, since each set is nonempty for a nonzero input space and bounded above
--   - encoding: C = lim_n χ(N^{⊗n})/n, P = lim_n P^(1)(N^{⊗n})/n, Q = lim_n Q^(1)(N^{⊗n})/n (Eqs. (2)–(4)) → capC, capP, capQ: the supremum over n ≥ 1 of the same ratios; reason: each single-letter quantity is superadditive on tensor powers (product ensembles), so by Fekete's lemma the limit exists and equals the supremum; the statement never uses the default value of a limit
-- source:
--   K. Li, A. Winter, X. Zou, G.-C. Guo, The private capacity of quantum channels is not additive, arXiv:0903.4308v2, P(A) = Q(A) = 0 for the 50% erasure channel (p. 3), p. 3

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_04.hex_23.Def_PrivCapNonAdd_Gadget

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

namespace PrivCapNonAdd

/-- arXiv:0903.4308v2, p. 3: the 50% erasure channel `𝒜` of input dimension `c` has
`P(𝒜) = Q(𝒜) = 0` (for every input space `ℂ^c`, `c ≥ 1`, and every erased state `c₀`). -/
theorem erasure_zero (c : Type) [Fintype c] [DecidableEq c] (c₀ : c) :
    (erasure c c₀).capP = 0 ∧ (erasure c c₀).capQ = 0 := by sorry

end PrivCapNonAdd
