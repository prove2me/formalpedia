-- Prove2me | Theorems.hex_cd.hex_50.Thm_QCMIRecon_proposition_9
-- name    : QCMIRecon.proposition_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:54.505947+00:00
-- url     : https://prove2.me/theorems/cd50b765-7f71-5667-af9c-0849ccc75724
-- title:
--   Proposition 9 (Eq. (17)) — the regularized reconstruction relative entropy (6b) is at least $\min_\Lambda\mathbb{M}S(\rho_{BCR}\|\Lambda\otimes\mathrm{id}_R(\rho_{BR}))$
-- statement:
--   For every state $\rho_{BCR}$ on finite-dimensional systems, the limit
--
--   $$
--   L=\lim_{n\to\infty}\min_{\Lambda_n:B^n\to B^nC^n}\frac1nS\big(\rho^{\otimes n}_{BCR}\big\|\Lambda_n\otimes\mathrm{id}_{R^n}(\rho^{\otimes n}_{BR})\big)
--   $$
--
--   exists and
--
--   $$
--   L\ge\min_{\Lambda:B\to BC}\mathbb{M}S\big(\rho_{BCR}\big\|\Lambda\otimes\mathrm{id}_R(\rho_{BR})\big)\qquad(35)
--   $$
--
--   where both minima range over all quantum channels and $\mathbb{M}S$ is the measured relative entropy.
--
--   Differences from the source:
--   - reading: $\lim_{n\to\infty}$ of the regularized minimum, its existence presupposed → an explicit clause: there is $L$ with $a_n\to L$ (in the extended reals), followed by the inequality for $L$; reason: the printed lim presupposes that the limit exists; stating existence keeps the printed claim and makes it meaningful (it holds by subadditivity of $n a_n$)
--   - reading: $\min_{\Lambda_n:B^n\to B^nC^n}$ → infimum over all quantum channels $B^n\to B^nC^n$ in the extended reals; reason: the inequalities are the same whether or not the minimum is attained; attainment is not asserted
--   - reading: $\min_{\Lambda:B\to BC}$ → infimum over all quantum channels $B\to BC$ in the extended reals; reason: the inequalities are the same whether or not the minimum is attained; attainment is not asserted
--   - encoding: unspecified logarithm base → base 2 for $S$, $I$, $\mathbb{M}S$ and $S_{1/2}$; reason: all quantities scale by the same factor under a change of base; base 2 matches the $2^\lambda$ of Lemma 4
--   - encoding: relative entropies, possibly $+\infty$ → values in `EReal`, $+\infty$ unless $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ (published `WildeQIT.QMemory.qRelEntropy`), $I(C:R|B)$ real and coerced; reason: Lean convention; the standard convention the minimizations need, same instances
--   - encoding: $\max_{M\in\mathcal M}$ over quantum-classical channels with a POVM $\{M_k\}$ and an orthonormal basis $\{|k\rangle\}$ → supremum over $m\in\mathbb N$ and POVMs with outcome set `Fin m`, outputs diagonal in the standard basis; reason: every finite outcome set is some `Fin m` up to relabelling, and the relative entropy is unitarily invariant, so the basis does not matter
--   - encoding: $\rho^{\otimes n}_{BCR}$ on $(BCR)^{\otimes n}$ compared with an operator on $B^nC^nR^n$ → the published `ShadowTomography.UpperBound.tensorPow ρ n` on `Fin n → (B × C) × R` reindexed by the canonical equivalence to `((Fin n → B) × (Fin n → C)) × (Fin n → R)`; reason: the implicit regrouping of tensor factors made explicit
--   - encoding: finite-dimensional Hilbert spaces $B$, $C$, $R$ and a state $\rho_{BCR}$ → finite index types, $\rho$ a positive semidefinite trace-one matrix indexed by `(B × C) × R`; reason: Lean convention for finite-dimensional quantum systems; same instances
-- source:
--   Brandão, Harrow, Oppenheim, Strelchuk, Quantum Conditional Mutual Information, Reconstructed States, and State Redistribution, arXiv:1411.4921v4, Proposition 9, p. 6

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.hex_65.hex_ee.Def_QCMIRecon_Systems
import Definitions.hex_32.hex_ce.Def_QCMIRecon_measRelEnt
import Definitions.hex_3a.hex_1f.Def_QCMIRecon_regRelEnt

open Matrix Filter Topology

namespace QCMIRecon

/-- **Proposition 9** (Eq. (17) in the main text; arXiv:1411.4921v4, Proposition 9, Eq. (35), p. 6).
For every state `ρ_BCR` one has

  `lim_{n→∞} min_{Λ : B^n → B^nC^n} (1/n) S(ρ^{⊗n}_{BCR} ‖ Λ ⊗ id_{R^n}(ρ^{⊗n}_{BR}))
     ≥ min_{Λ : B → BC} MS(ρ_BCR ‖ Λ ⊗ id_R(ρ_BR))`.

The limit exists (stated as a clause); both minima range over all quantum channels and are written
as infima in `EReal`; `MS` is the measured relative entropy (base 2). -/
theorem proposition_9 {B C R : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype R] [DecidableEq R] (ρ : Matrix ((B × C) × R) ((B × C) × R) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) :
    ∃ L : EReal, Tendsto (fun n : ℕ => regRate ρ n) atTop (𝓝 L) ∧
      (⨅ Λ : {Λ : Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ //
          WildeQIT.EntBreaking.IsQuantumChannel Λ}, measRelEnt ρ (recon Λ.1 ρ)) ≤ L := by sorry

end QCMIRecon
