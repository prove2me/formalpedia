-- Prove2me | Theorems.hex_b6.hex_ff.Thm_PrivCapNonAdd_eq_9
-- name    : PrivCapNonAdd.eq_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:12.168823+00:00
-- url     : https://prove2.me/theorems/b6ff81a7-cdd1-5dae-ab11-0f76ed3cbdb1
-- title:
--   Eq. (9) — $P(\mathcal T^k_{\mathcal N}\otimes\mathcal A)\ge Q(\mathcal T^k_{\mathcal N}\otimes\mathcal A)\ge Q_E(\mathcal N)$
-- statement:
--   For every channel $\mathcal N=\operatorname{Tr}_EV(\cdot)V^\dagger$ and every $k\ge1$, let $\mathcal A$ be the 50% erasure channel of input dimension $c=|E|^{2k}$. Then
--   $$P(\mathcal T^k_{\mathcal N}\otimes\mathcal A)\ \ge\ Q(\mathcal T^k_{\mathcal N}\otimes\mathcal A)\ \ge\ Q_E(\mathcal N)\qquad(9),$$
--   where $Q_E(\mathcal N)=\max_\rho\frac12[H(\rho)+H(\mathcal N(\rho))-H((\mathrm{id}\otimes\mathcal N)\varphi_\rho)]$.
--
--   Differences from the source:
--   - reading: any integer k → k : ℕ+ (k ≥ 1); reason: δ(k) = (5 + 4 log|E|)/k and the k registers A11, …, A1k need k ≥ 1
--   - reading: channels with a classical output, e.g. the label [U] of T^k_N realized as mutually orthogonal states (p. 5); quantities conditional on B0 are averages over its classical values (p. 6) → LChannel: a probability space (Ω, μ) with a measurable family ω ↦ V_ω of Stinespring isometries into B ⊗ E (one finite environment E; the environment also holds the label); every label-conditional entropy, Holevo, private and coherent information is the μ-average of the quantity at fixed ω; reason: the label of T^k_N is a Haar unitary, a continuum, so the paper's [U] is modelled as a measured classical register; for finitely many label values this is the usual cq output; an ordinary channel is LChannel.ofIso (one label value)
--   - reading: the 50% erasure channel A of input dimension c (output: C and the erasure flag D) → erasure c c0: ρ ↦ ½ ρ ⊗ |0⟩⟨0|_D + ½ |c0⟩⟨c0|_C ⊗ |1⟩⟨1|_D, output C ⊗ D with D = ℂ^2; reason: the paper names the quantum output C and the flag D (p. 3); the usual (c+1)-dimensional erasure output is isometric to this one, with the same capacities
--   - generalization: a fixed erased state → every erased state c0 ∈ C (a computational basis vector); reason: the paper's choice |0⟩ is one instance; the statement holds for each choice
--   - reading: Q_E(N), the entanglement-assisted quantum capacity of N [21] → QE: the BSST formula max_ρ ½[H(ρ) + H(N(ρ)) − H((id ⊗ N)φ_ρ)] with the canonical purification φ_ρ; reason: the paper uses Q_E only through this formula, quoted from [21] on p. 3; the operational theorem of [21] is not part of the mission
--   - encoding: max over finite ensembles {p_i, ρ_i} (χ, P^(1)) or over states ρ (Q^(1), Q_E) → sSup of the set of attained values (sSup of a nonempty set bounded above by log2 of the output dimension); reason: the maximum, where attained, is the supremum; no default value of sSup enters, since each set is nonempty for a nonzero input space and bounded above
--   - encoding: C = lim_n χ(N^{⊗n})/n, P = lim_n P^(1)(N^{⊗n})/n, Q = lim_n Q^(1)(N^{⊗n})/n (Eqs. (2)–(4)) → capC, capP, capQ: the supremum over n ≥ 1 of the same ratios; reason: each single-letter quantity is superadditive on tensor powers (product ensembles), so by Fekete's lemma the limit exists and equals the supremum; the statement never uses the default value of a limit
--   - encoding: A1 = A11 ⊗ … ⊗ A1k, each A1ℓ of dimension |E|^2 with a fixed computational basis {|j⟩}, j = 1, …, |E|^2 → CtrlReg k e = Fin k → e × e, the computational basis indexed by e × e, registers indexed 0, …, k−1; reason: relabelling of a basis of the same dimension c = |E|^{2k}; the Weyl operator W_j is indexed by the same j ∈ E × E
-- source:
--   K. Li, A. Winter, X. Zou, G.-C. Guo, The private capacity of quantum channels is not additive, arXiv:0903.4308v2, Eq. (9), p. 3

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_04.hex_23.Def_PrivCapNonAdd_Gadget

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

namespace PrivCapNonAdd

/-- arXiv:0903.4308v2, Eq. (9) (p. 3): for every channel `𝒩 = Tr_E V(·)V†` and every `k ≥ 1`, with
`𝒜` the 50% erasure channel of input dimension `c = |E|^{2k}`:
`P(𝒯^k_𝒩 ⊗ 𝒜) ≥ Q(𝒯^k_𝒩 ⊗ 𝒜) ≥ Q_E(𝒩)`. -/
theorem eq_9 {a2 b e : Type} [Fintype a2] [DecidableEq a2] [Fintype b] [DecidableEq b]
    [Fintype e] [DecidableEq e] (V : Matrix (b × e) a2 ℂ) (hV : IsIsometry V) (k : ℕ+)
    (c₀ : CtrlReg k e) :
    ((gadget V k).tensor (erasure (CtrlReg k e) c₀)).capQ ≤
        ((gadget V k).tensor (erasure (CtrlReg k e) c₀)).capP ∧
      QE (channelOf V) ≤ ((gadget V k).tensor (erasure (CtrlReg k e) c₀)).capQ := by sorry

end PrivCapNonAdd
