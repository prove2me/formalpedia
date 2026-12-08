-- Prove2me | Theorems.hex_c9.hex_e2.Thm_PrivCapNonAdd_theorem_1
-- name    : PrivCapNonAdd.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:24.009797+00:00
-- url     : https://prove2.me/theorems/c9e2304a-e45f-55cc-9d3d-ff030f9f9c35
-- title:
--   Theorem 1 — $\chi(\mathcal N\otimes\mathcal E)\le\chi(\mathcal T\otimes\mathcal E)\le\chi(\mathcal N\otimes\mathcal E)+\delta(k)$ and the same for $C$, $\mathcal T=\mathcal T^k_N$
-- statement:
--   Let $\mathcal N=\operatorname{Tr}_EV(\cdot)V^\dagger$ be any channel with input space $A$, output space $B$ and environment $E$, given by an isometry $V:A\to B\otimes E$. Let $k\ge1$ and $\delta(k)=\frac1k(5+4\log_2|E|)$. Then for every channel $\mathcal E$, including channels with a classical label output such as $\mathcal T^{k'}_{\mathcal N'}$ and tensor products of such,
--   $$\chi(\mathcal N\otimes\mathcal E)\ \le\ \chi(\mathcal T^k_{\mathcal N}\otimes\mathcal E)\ \le\ \chi(\mathcal N\otimes\mathcal E)+\delta(k)\qquad(8).$$
--   As a consequence,
--   $$C(\mathcal N)\ \le\ C(\mathcal T^k_{\mathcal N})\ \le\ C(\mathcal N)+\delta(k).$$
--
--   Differences from the source:
--   - reading: any integer k → k : ℕ+ (k ≥ 1); reason: δ(k) = (5 + 4 log|E|)/k and the k registers A11, …, A1k need k ≥ 1
--   - generalization: an arbitrary channel 𝓔 with input A3 and output B3 → 𝓔 any valid LChannel (a channel with a classical label output, e.g. T^{k'}_{N'} or a tensor product of such); reason: the induction from (8) to the capacity bound needs 𝓔 = (T^k_N)^{⊗(n-1)}; an ordinary channel is the special case LChannel.ofIso of its Stinespring isometry
--   - reading: channels with a classical output, e.g. the label [U] of T^k_N realized as mutually orthogonal states (p. 5); quantities conditional on B0 are averages over its classical values (p. 6) → LChannel: a probability space (Ω, μ) with a measurable family ω ↦ V_ω of Stinespring isometries into B ⊗ E (one finite environment E; the environment also holds the label); every label-conditional entropy, Holevo, private and coherent information is the μ-average of the quantity at fixed ω; reason: the label of T^k_N is a Haar unitary, a continuum, so the paper's [U] is modelled as a measured classical register; for finitely many label values this is the usual cq output; an ordinary channel is LChannel.ofIso (one label value)
--   - encoding: max over finite ensembles {p_i, ρ_i} (χ, P^(1)) or over states ρ (Q^(1), Q_E) → sSup of the set of attained values (sSup of a nonempty set bounded above by log2 of the output dimension); reason: the maximum, where attained, is the supremum; no default value of sSup enters, since each set is nonempty for a nonzero input space and bounded above
--   - encoding: C = lim_n χ(N^{⊗n})/n, P = lim_n P^(1)(N^{⊗n})/n, Q = lim_n Q^(1)(N^{⊗n})/n (Eqs. (2)–(4)) → capC, capP, capQ: the supremum over n ≥ 1 of the same ratios; reason: each single-letter quantity is superadditive on tensor powers (product ensembles), so by Fekete's lemma the limit exists and equals the supremum; the statement never uses the default value of a limit
--   - encoding: A1 = A11 ⊗ … ⊗ A1k, each A1ℓ of dimension |E|^2 with a fixed computational basis {|j⟩}, j = 1, …, |E|^2 → CtrlReg k e = Fin k → e × e, the computational basis indexed by e × e, registers indexed 0, …, k−1; reason: relabelling of a basis of the same dimension c = |E|^{2k}; the Weyl operator W_j is indexed by the same j ∈ E × E
-- source:
--   K. Li, A. Winter, X. Zou, G.-C. Guo, The private capacity of quantum channels is not additive, arXiv:0903.4308v2, Theorem 1, p. 3

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_04.hex_23.Def_PrivCapNonAdd_Gadget

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

namespace PrivCapNonAdd

/-- arXiv:0903.4308v2, Theorem 1 (p. 3): for any channel `𝒩 = Tr_E V(·)V†` with input `A`, output
`B`, environment `E` and any integer `k ≥ 1`, let `δ(k) = (5 + 4 log₂|E|)/k`. Then for every
channel `𝓔` (possibly with a classical label output, e.g. `𝒯^{k'}_{𝒩'}` or a tensor product of such)
`χ(𝒩 ⊗ 𝓔) ≤ χ(𝒯^k_𝒩 ⊗ 𝓔) ≤ χ(𝒩 ⊗ 𝓔) + δ(k)` (8), and `C(𝒩) ≤ C(𝒯^k_𝒩) ≤ C(𝒩) + δ(k)`. -/
theorem theorem_1 {a2 b e : Type} [Fintype a2] [DecidableEq a2] [Fintype b] [DecidableEq b]
    [Fintype e] [DecidableEq e] (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V) (k : ℕ+) :
    (∀ (a3 b3 : Type) [Fintype a3] [DecidableEq a3] [Fintype b3] [DecidableEq b3]
        (𝓔 : LChannel a3 b3), 𝓔.IsValid →
        ((LChannel.ofIso V).tensor 𝓔).chi ≤ ((gadget V k).tensor 𝓔).chi ∧
          ((gadget V k).tensor 𝓔).chi ≤ ((LChannel.ofIso V).tensor 𝓔).chi + deltaK e k) ∧
      (LChannel.ofIso V).capC ≤ (gadget V k).capC ∧
      (gadget V k).capC ≤ (LChannel.ofIso V).capC + deltaK e k := by sorry

end PrivCapNonAdd
