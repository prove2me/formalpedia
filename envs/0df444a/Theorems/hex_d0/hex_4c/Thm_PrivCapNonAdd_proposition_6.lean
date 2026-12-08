-- Prove2me | Theorems.hex_d0.hex_4c.Thm_PrivCapNonAdd_proposition_6
-- name    : PrivCapNonAdd.proposition_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:23.573438+00:00
-- url     : https://prove2.me/theorems/d04c4712-a13e-55f9-b0ec-97648d05216c
-- title:
--   Proposition 6 — if $I(J_1^k;A_2B_3|B_0)\ge4\log|E|$ there is $U_0$ with $H(B_1B_2B_3|B_0)\ge\sum_jp_j(U_0)H_{\phi_j(U_0)}(B_2B_3)+\log|E|$
-- statement:
--   Let $\mathcal N=\operatorname{Tr}_EV(\cdot)V^\dagger$, $k\ge1$, and let $\mathcal E$ be a channel from $A_3$ to $B_3$, possibly with a classical label output. Consider the joint channel $\mathcal T^k_{\mathcal N}\otimes\mathcal E$ with input state $\phi^{A_1A_2A_3}$ and $\sigma^{A_1A_2B_3}=(\mathrm{id}_{A_1A_2}\otimes\mathcal E)\phi$. If $I(J_1^k;A_2B_3\mid B_0)\ge4\log_2|E|$, then there is a unitary $U_0$ on $A_1$ such that
--   $$H(B_1B_2B_3\mid B_0)\ \ge\ \sum_{j_1\dots j_k}p_{j_1^k}(U_0)\,H_{\phi_{j_1^k}(U_0)}(B_2B_3)+\log_2|E|,$$
--   where $p_{j_1^k}(U_0)\,\phi_{j_1^k}(U_0)^{A_2A_3}=\langle j_1\dots j_k|U_0\phi U_0^\dagger|j_1\dots j_k\rangle$ and $H_{\phi_{j}(U_0)}(B_2B_3)$ is the entropy of $(\mathcal N\otimes\mathcal E)(\phi_{j}(U_0))$. A term with $p_{\vec j}(U_0)=0$ contributes $0$.
--
--   Differences from the source:
--   - reading: any integer k → k : ℕ+ (k ≥ 1); reason: δ(k) = (5 + 4 log|E|)/k and the k registers A11, …, A1k need k ≥ 1
--   - generalization: an arbitrary channel 𝓔 with input A3 and output B3 → 𝓔 any valid LChannel (a channel with a classical label output, e.g. T^{k'}_{N'} or a tensor product of such); reason: the induction from (8) to the capacity bound needs 𝓔 = (T^k_N)^{⊗(n-1)}; an ordinary channel is the special case LChannel.ofIso of its Stinespring isometry
--   - reading: channels with a classical output, e.g. the label [U] of T^k_N realized as mutually orthogonal states (p. 5); quantities conditional on B0 are averages over its classical values (p. 6) → LChannel: a probability space (Ω, μ) with a measurable family ω ↦ V_ω of Stinespring isometries into B ⊗ E (one finite environment E; the environment also holds the label); every label-conditional entropy, Holevo, private and coherent information is the μ-average of the quantity at fixed ω; reason: the label of T^k_N is a Haar unitary, a continuum, so the paper's [U] is modelled as a measured classical register; for finitely many label values this is the usual cq output; an ordinary channel is LChannel.ofIso (one label value)
--   - reading: H(B2B3) and H_{φ_j(U0)}(B2B3), entropies of the B2B3 output (not conditioned on B0) → the output entropy of N ⊗ 𝓔 on Tr_{A1} φ (resp. on φ_j(U0)), averaged over the label of 𝓔 when 𝓔 has one; reason: the B2B3 marginal of the output of T^k_N ⊗ 𝓔 on φ is (N ⊗ 𝓔)(φ^{A2A3}) for every U; for a labelled 𝓔 its label is conditioned on throughout, as for B0
--   - encoding: A1 = A11 ⊗ … ⊗ A1k, each A1ℓ of dimension |E|^2 with a fixed computational basis {|j⟩}, j = 1, …, |E|^2 → CtrlReg k e = Fin k → e × e, the computational basis indexed by e × e, registers indexed 0, …, k−1; reason: relabelling of a basis of the same dimension c = |E|^{2k}; the Weyl operator W_j is indexed by the same j ∈ E × E
-- source:
--   K. Li, A. Winter, X. Zou, G.-C. Guo, The private capacity of quantum channels is not additive, arXiv:0903.4308v2, Proposition 6, p. 7

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_04.hex_23.Def_PrivCapNonAdd_Gadget

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

namespace PrivCapNonAdd

/-- arXiv:0903.4308v2, Proposition 6 (p. 7): for the joint channel `𝒯^k_𝒩 ⊗ 𝓔` with input state
`φ^{A1A2A3}` and `σ^{A1A2B3} = (id_{A1A2} ⊗ 𝓔)φ`: if `I(J_1^k; A2B3|B0) ≥ 4 log₂|E|` then there
is a unitary `U₀` on `A1` with
`H(B1B2B3|B0) ≥ Σ_{j⃗} p_{j⃗}(U₀) H_{φ_{j⃗}(U₀)}(B2B3) + log₂|E|`, where
`p_{j⃗}(U₀) φ_{j⃗}(U₀) = ⟨j⃗|U₀ φ U₀†|j⃗⟩` and `H_{φ_{j⃗}(U₀)}(B2B3)` is the entropy of
`(𝒩 ⊗ 𝓔)(φ_{j⃗}(U₀))` (conditional on the label of `𝓔`). -/
theorem proposition_6 {a2 b e a3 b3 : Type} [Fintype a2] [DecidableEq a2] [Fintype b]
    [DecidableEq b] [Fintype e] [DecidableEq e] [Fintype a3] [DecidableEq a3] [Fintype b3]
    [DecidableEq b3] (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V) (k : ℕ+)
    (𝓔 : LChannel a3 b3) (h𝓔 : 𝓔.IsValid)
    (φ : Matrix ((CtrlReg k e × a2) × a3) ((CtrlReg k e × a2) × a3) ℂ) (hφ : IsDensity φ)
    (hI : 4 * Real.logb 2 (Fintype.card e) ≤ gadgetMutJQ 𝓔 Finset.univ φ) :
    ∃ U₀ : Ud (CtrlReg k e),
      ∑ j, collapseProb U₀ φ j * ((LChannel.ofIso V).tensor 𝓔).condEnt (collapseState U₀ φ j) +
          Real.logb 2 (Fintype.card e) ≤
        ((gadget V k).tensor 𝓔).condEnt φ := by sorry

end PrivCapNonAdd
