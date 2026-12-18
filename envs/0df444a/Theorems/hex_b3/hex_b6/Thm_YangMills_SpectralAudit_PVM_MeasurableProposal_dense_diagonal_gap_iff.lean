-- Prove2me | Theorems.hex_b3.hex_b6.Thm_YangMills_SpectralAudit_PVM_MeasurableProposal_dense_diagonal_gap_iff
-- name    : YangMills.SpectralAudit.PVM.MeasurableProposal.dense_diagonal_gap_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-18T10:31:48.196168+00:00
-- url     : https://prove2.me/theorems/b3b6a9a1-117a-5f3b-b315-3e5345965c6f
-- title:
--   Dense diagonal gaps over Borel spectral data
-- statement:
--   Work on a complex Hilbert space with a `MeasurableData` spectral datum $D$. Its projection $E$ satisfies the projection laws on Borel sets, and each vector has a finite scalar spectral measure $\mu_x$. Write $Q=E((0,\infty))$ for projection onto the nonvacuum sector and $c_D(x,t)=\operatorname{Re}\langle x,S(t)x\rangle$ for the diagonal correlation at time $t$. The datum identifies $c_D(x,t)$ with the Laplace transform of $\mu_x$ whenever $t\ge0$.
--
--   For a fixed $m>0$ and a family $\mathcal T$ dense after applying $Q$ in the sense of `DenseTestFamily`, the spectral-gap condition is equivalent to a common decay rate on the test correlations:
--
--   $$E((0,m))=0\ \Longleftrightarrow\ \forall d\in\mathcal T,\ \exists C_d\in\mathbb R,\ \exists s_d:\mathbb N\to\mathbb R,\quad s_d(k)\to+\infty,\ orall k,\ c_D(Qd,s_d(k))\le C_d e^{-m s_d(k)}.$$
--
--   Here $s_d:\mathbb N\to\mathbb R,\quad s_d(k)\to+\infty$ means that $s_d(k)\to+\infty$. Constants and observation sequences may depend on the test vector, while $m$ is common. The theorem gives a dense-diagonal characterization of an operator spectral gap; it does not supply such an $m$ for a physical Hamiltonian.
-- source:
--   Direct Borel-interface transport of the kernel-checked argument in results/yang-mills-spectral/DenseDiagonal.lean (the full dense_diagonal_gap_iff proof), using the archived Borel weak-data interface and the already-Proved scalar Laplace bound. Local implementation: prove2me_workspace/Solutions/Sol_YangMills_SpectralAudit_PVM_MeasurableProposal_dense_diagonal_gap_iff.lean. Distinct from PVM.dense_diagonal_gap_iff: its all-set Data assumptions cannot be used for an arbitrary measurable-only PVM, as established by the published nonmeasurable-projection counterexample. No physical Wilson/RG or uniform infrared estimate is asserted.

import Definitions.hex_a6.hex_ff.Def_YangMillsBorelSpectral_Defs
import Theorems.hex_51.hex_4e.Thm_YangMills_SpectralAudit_PVM_diagonalLaplace_le_of_no_low_mass

open YangMills.SpectralAudit.PVM.MeasurableProposal
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
noncomputable section

theorem YangMills.SpectralAudit.PVM.MeasurableProposal.dense_diagonal_gap_iff (D : MeasurableData H) {m : ℝ} (hm : 0 < m)
    {𝒟 : Set H} (hdense : DenseTestFamily D 𝒟) :
    GapAt D m ↔ ∀ d ∈ 𝒟, ∃ C : ℝ, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
      ∀ k, cor D (nonvacuum D d) (s k) ≤ C * Real.exp (-m * s k) := by sorry
