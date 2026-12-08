-- Prove2me | Theorems.hex_4d.hex_67.Thm_QCMIRecon_theorem_1
-- name    : QCMIRecon.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:57.234694+00:00
-- url     : https://prove2.me/theorems/4d671a02-0e79-5f9b-931b-37673ef289b5
-- title:
--   Theorem 1 — $I(C:R|B)_\rho\ge$ regularized reconstruction relative entropy (6b) $\ge\min_\Lambda\mathbb{M}S$ (6c) $\ge\min_\Lambda S_{1/2}$ (6d)
-- statement:
--   For every state $\rho_{BCR}$ on finite-dimensional systems, the limit in (6b) exists and
--
--   $$
--   \begin{aligned}
--   I(C:R|B)_\rho\ &\ge\ \lim_{n\to\infty}\min_{\Lambda_n:B^n\to B^nC^n}\frac1nS\big(\rho^{\otimes n}_{BCR}\big\|\Lambda_n\otimes\mathrm{id}_{R^n}(\rho^{\otimes n}_{BR})\big) &(6\mathrm b)\\
--   &\ge\ \min_{\Lambda:B\to BC}\mathbb{M}S\big(\rho_{BCR}\big\|\Lambda\otimes\mathrm{id}_R(\rho_{BR})\big) &(6\mathrm c)\\
--   &\ge\ \min_{\Lambda:B\to BC}S_{1/2}\big(\rho_{BCR}\big\|\Lambda\otimes\mathrm{id}_R(\rho_{BR})\big). &(6\mathrm d)
--   \end{aligned}
--   $$
--
--   Every minimum ranges over all quantum channels. (6d) is the Fawzi–Renner inequality; (6c) strengthens it with the measured relative entropy, and (6b) shows that an asymptotic version of the Li–Winter conjecture holds.
--
--   Differences from the source:
--   - reading: $\lim_{n\to\infty}$ of the regularized minimum, its existence presupposed → an explicit clause: there is $L$ with $a_n\to L$ (in the extended reals), followed by the inequality for $L$; reason: the printed lim presupposes that the limit exists; stating existence keeps the printed claim and makes it meaningful (it holds by subadditivity of $n a_n$)
--   - reading: $\min_{\Lambda_n:B^n\to B^nC^n}$ → infimum over all quantum channels $B^n\to B^nC^n$ in the extended reals; reason: the inequalities are the same whether or not the minimum is attained; attainment is not asserted
--   - reading: $\min_{\Lambda:B\to BC}$ → infimum over all quantum channels $B\to BC$ in the extended reals; reason: the inequalities are the same whether or not the minimum is attained; attainment is not asserted
--   - encoding: unspecified logarithm base → base 2 for $S$, $I$, $\mathbb{M}S$ and $S_{1/2}$; reason: all quantities scale by the same factor under a change of base; base 2 matches the $2^\lambda$ of Lemma 4
--   - encoding: relative entropies, possibly $+\infty$ → values in `EReal`, $+\infty$ unless $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ (published `WildeQIT.QMemory.qRelEntropy`), $I(C:R|B)$ real and coerced; reason: Lean convention; the standard convention the minimizations need, same instances
--   - encoding: $\max_{M\in\mathcal M}$ over quantum-classical channels with a POVM $\{M_k\}$ and an orthonormal basis $\{|k\rangle\}$ → supremum over $m\in\mathbb N$ and POVMs with outcome set `Fin m`, outputs diagonal in the standard basis; reason: every finite outcome set is some `Fin m` up to relabelling, and the relative entropy is unitarily invariant, so the basis does not matter
--   - encoding: $F(\rho,\sigma)=\operatorname{tr}[(\sigma^{1/2}\rho\sigma^{1/2})^{1/2}]$ → published root fidelity `WildeQIT.rootFidelity` $=\|\sqrt\rho\sqrt\sigma\|_1$; $S_{1/2}=+\infty$ when $F=0$; reason: the two expressions agree on positive semidefinite matrices, the only arguments used
--   - encoding: $\rho^{\otimes n}_{BCR}$ on $(BCR)^{\otimes n}$ compared with an operator on $B^nC^nR^n$ → the published `ShadowTomography.UpperBound.tensorPow ρ n` on `Fin n → (B × C) × R` reindexed by the canonical equivalence to `((Fin n → B) × (Fin n → C)) × (Fin n → R)`; reason: the implicit regrouping of tensor factors made explicit
--   - encoding: finite-dimensional Hilbert spaces $B$, $C$, $R$ and a state $\rho_{BCR}$ → finite index types, $\rho$ a positive semidefinite trace-one matrix indexed by `(B × C) × R`; reason: Lean convention for finite-dimensional quantum systems; same instances
-- source:
--   Brandão, Harrow, Oppenheim, Strelchuk, Quantum Conditional Mutual Information, Reconstructed States, and State Redistribution, arXiv:1411.4921v4, Theorem 1, p. 2

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.hex_65.hex_ee.Def_QCMIRecon_Systems
import Definitions.hex_66.hex_a6.Def_QCMIRecon_cmi
import Definitions.hex_32.hex_ce.Def_QCMIRecon_measRelEnt
import Definitions.hex_b9.hex_a0.Def_QCMIRecon_renyiHalf
import Definitions.hex_3a.hex_1f.Def_QCMIRecon_regRelEnt

open Matrix Filter Topology

namespace QCMIRecon

/-- **Theorem 1** (arXiv:1411.4921v4, Theorem 1, Eqs. (6a)–(6d), p. 2). For every state `ρ_BCR`,

  `I(C : R|B)_ρ                                                              (6a)`
  `≥ lim_{n→∞} min_{Λ_n : B^n → B^nC^n} (1/n) S(ρ^{⊗n}_{BCR} ‖ Λ_n ⊗ id_{R^n}(ρ^{⊗n}_{BR}))   (6b)`
  `≥ min_{Λ : B → BC} MS(ρ_BCR ‖ Λ ⊗ id_R(ρ_BR))                             (6c)`
  `≥ min_{Λ : B → BC} S_{1/2}(ρ_BCR ‖ Λ ⊗ id_R(ρ_BR))                        (6d)`.

The limit in (6b) exists (stated as a clause, with value `L`). Every minimum ranges over all quantum
channels and is written as an infimum in `EReal`. `S`, `MS`, `S_{1/2}` and `I` use base-2
logarithms; `S` and `MS` are `+∞` off support and `S_{1/2}` is `+∞` at zero fidelity. -/
theorem theorem_1 {B C R : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype R] [DecidableEq R] (ρ : Matrix ((B × C) × R) ((B × C) × R) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) :
    ∃ L : EReal, Tendsto (fun n : ℕ => regRate ρ n) atTop (𝓝 L) ∧
      L ≤ ((cmi ρ : ℝ) : EReal) ∧
      (⨅ Λ : {Λ : Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ //
          WildeQIT.EntBreaking.IsQuantumChannel Λ}, measRelEnt ρ (recon Λ.1 ρ)) ≤ L ∧
      (⨅ Λ : {Λ : Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ //
          WildeQIT.EntBreaking.IsQuantumChannel Λ}, renyiHalf ρ (recon Λ.1 ρ)) ≤
        (⨅ Λ : {Λ : Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ //
          WildeQIT.EntBreaking.IsQuantumChannel Λ}, measRelEnt ρ (recon Λ.1 ρ)) := by sorry

end QCMIRecon
