-- Prove2me | Theorems.hex_72.hex_51.Thm_QCMIRecon_classical_optimality
-- name    : QCMIRecon.classical_optimality
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:24.037852+00:00
-- url     : https://prove2.me/theorems/7251e67d-2a07-5380-9b1b-76e8f656cfd8
-- title:
--   Remark (p. 2) — for classical $\rho_{BCR}$, $\min_\Lambda\mathbb{M}S(\rho_{BCR}\|\Lambda\otimes\mathrm{id}_R(\rho_{BR}))=I(C:R|B)_\rho$: the bound (6c) is optimal
-- statement:
--   For every classical state $\rho_{BCR}=\sum_{b,c,r}p(b,c,r)\,|b\rangle\langle b|\otimes|c\rangle\langle c|\otimes|r\rangle\langle r|$ (orthonormal bases of $B$, $C$, $R$, $p$ a probability distribution),
--
--   $$
--   \min_{\Lambda:B\to BC}\mathbb{M}S\big(\rho_{BCR}\big\|\Lambda\otimes\mathrm{id}_R(\rho_{BR})\big)=I(C:R|B)_\rho ,
--   $$
--
--   the minimum over all quantum channels. So the lower bound (6c) of Theorem 1 is attained on classical states: "$\ge$" is Theorem 1, and "$\le$" follows from the classical reconstruction channel of Eq. (2) and $\mathbb{M}S\le S$.
--
--   Differences from the source:
--   - reading: "(6c) is optimal at least for classical states" → equality of (6c) and (6a) for every classical state; reason: optimality of a lower bound means it is attained; the remark derives it from one side of Eq. (2)
--   - reading: $\min_{\Lambda:B\to BC}$ → infimum over all quantum channels $B\to BC$ in the extended reals; reason: the inequalities are the same whether or not the minimum is attained; attainment is not asserted
--   - encoding: unspecified logarithm base → base 2 for $S$, $I$, $\mathbb{M}S$ and $S_{1/2}$; reason: all quantities scale by the same factor under a change of base; base 2 matches the $2^\lambda$ of Lemma 4
--   - encoding: relative entropies, possibly $+\infty$ → values in `EReal`, $+\infty$ unless $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ (published `WildeQIT.QMemory.qRelEntropy`), $I(C:R|B)$ real and coerced; reason: Lean convention; the standard convention the minimizations need, same instances
--   - encoding: $\max_{M\in\mathcal M}$ over quantum-classical channels with a POVM $\{M_k\}$ and an orthonormal basis $\{|k\rangle\}$ → supremum over $m\in\mathbb N$ and POVMs with outcome set `Fin m`, outputs diagonal in the standard basis; reason: every finite outcome set is some `Fin m` up to relabelling, and the relative entropy is unitarily invariant, so the basis does not matter
--   - encoding: classical: diagonal in orthonormal bases $\{|b\rangle\},\{|c\rangle\},\{|r\rangle\}$ → $\rho=U\operatorname{diag}(p)U^\dagger$ with $U=U_B\otimes U_C\otimes U_R$ unitary and $p$ a probability distribution; reason: the bases are the columns of the unitaries; any local bases
--   - encoding: finite-dimensional Hilbert spaces $B$, $C$, $R$ and a state $\rho_{BCR}$ → finite index types, $\rho$ a positive semidefinite trace-one matrix indexed by `(B × C) × R`; reason: Lean convention for finite-dimensional quantum systems; same instances
-- source:
--   Brandão, Harrow, Oppenheim, Strelchuk, Quantum Conditional Mutual Information, Reconstructed States, and State Redistribution, arXiv:1411.4921v4, Remark (p. 2): optimality of Eq. (6c) for classical states, p. 2

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.hex_65.hex_ee.Def_QCMIRecon_Systems
import Definitions.hex_66.hex_a6.Def_QCMIRecon_cmi
import Definitions.hex_32.hex_ce.Def_QCMIRecon_measRelEnt
import Definitions.hex_9e.hex_c7.Def_QCMIRecon_IsClassicalState

open Matrix

namespace QCMIRecon

/-- **Remark (p. 2): optimality of Eq. (6c) for classical states** (arXiv:1411.4921v4, p. 2). For
every classical state `ρ_BCR` (diagonal in a product of orthonormal bases of `B`, `C`, `R`),

  `min_{Λ : B → BC} MS(ρ_BCR ‖ Λ ⊗ id_R(ρ_BR)) = I(C : R|B)_ρ`,

so the lower bound (6c) of Theorem 1 is attained. The minimum ranges over all quantum channels and is
written as an infimum in `EReal`; all quantities are base 2. -/
theorem classical_optimality {B C R : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype R] [DecidableEq R] (ρ : Matrix ((B × C) × R) ((B × C) × R) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hcl : IsClassicalState ρ) :
    (⨅ Λ : {Λ : Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ //
        WildeQIT.EntBreaking.IsQuantumChannel Λ}, measRelEnt ρ (recon Λ.1 ρ)) =
      ((cmi ρ : ℝ) : EReal) := by sorry

end QCMIRecon
