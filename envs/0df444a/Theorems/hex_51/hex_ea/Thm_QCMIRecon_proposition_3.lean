-- Prove2me | Theorems.hex_51.hex_ea.Thm_QCMIRecon_proposition_3
-- name    : QCMIRecon.proposition_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:57.072666+00:00
-- url     : https://prove2.me/theorems/51eace8a-a52c-5b0c-9f77-81a113744b49
-- title:
--   Proposition 3 — $I(C:R|B)_\rho\ge\lim_n\min_{\Lambda_n}\frac1nS(\rho^{\otimes n}_{BCR}\|\Lambda_n\otimes\mathrm{id}_{R^n}(\rho^{\otimes n}_{BR}))$
-- statement:
--   For every state $\rho_{BCR}$ on finite-dimensional systems, the limit
--
--   $$
--   L=\lim_{n\to\infty}\min_{\Lambda_n:B^n\to B^nC^n}\frac1nS\big(\rho^{\otimes n}_{BCR}\big\|\Lambda_n\otimes\mathrm{id}_{R^n}(\rho^{\otimes n}_{BR})\big)
--   $$
--
--   exists, and $I(C:R|B)_\rho\ge L$ (Eq. (9)). The minimum ranges over all quantum channels $\Lambda_n:B^n\to B^nC^n$. The proof uses state redistribution: Bob mocks Alice's message by the maximally mixed state.
--
--   Differences from the source:
--   - reading: $\lim_{n\to\infty}$ of the regularized minimum, its existence presupposed → an explicit clause: there is $L$ with $a_n\to L$ (in the extended reals), followed by the inequality for $L$; reason: the printed lim presupposes that the limit exists; stating existence keeps the printed claim and makes it meaningful (it holds by subadditivity of $n a_n$)
--   - reading: $\min_{\Lambda_n:B^n\to B^nC^n}$ → infimum over all quantum channels $B^n\to B^nC^n$ in the extended reals; reason: the inequalities are the same whether or not the minimum is attained; attainment is not asserted
--   - encoding: unspecified logarithm base → base 2 for $S$, $I$, $\mathbb{M}S$ and $S_{1/2}$; reason: all quantities scale by the same factor under a change of base; base 2 matches the $2^\lambda$ of Lemma 4
--   - encoding: relative entropies, possibly $+\infty$ → values in `EReal`, $+\infty$ unless $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ (published `WildeQIT.QMemory.qRelEntropy`), $I(C:R|B)$ real and coerced; reason: Lean convention; the standard convention the minimizations need, same instances
--   - encoding: $\rho^{\otimes n}_{BCR}$ on $(BCR)^{\otimes n}$ compared with an operator on $B^nC^nR^n$ → the published `ShadowTomography.UpperBound.tensorPow ρ n` on `Fin n → (B × C) × R` reindexed by the canonical equivalence to `((Fin n → B) × (Fin n → C)) × (Fin n → R)`; reason: the implicit regrouping of tensor factors made explicit
--   - encoding: finite-dimensional Hilbert spaces $B$, $C$, $R$ and a state $\rho_{BCR}$ → finite index types, $\rho$ a positive semidefinite trace-one matrix indexed by `(B × C) × R`; reason: Lean convention for finite-dimensional quantum systems; same instances
-- source:
--   Brandão, Harrow, Oppenheim, Strelchuk, Quantum Conditional Mutual Information, Reconstructed States, and State Redistribution, arXiv:1411.4921v4, Proposition 3, p. 3

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_66.hex_a6.Def_QCMIRecon_cmi
import Definitions.hex_3a.hex_1f.Def_QCMIRecon_regRelEnt

open Matrix Filter Topology

namespace QCMIRecon

/-- **Proposition 3** (arXiv:1411.4921v4, Proposition 3, Eq. (9), p. 3). For every state `ρ_BCR`,

  `I(C : R|B)_ρ ≥ lim_{n→∞} min_{Λ : B^n → B^nC^n} (1/n) S(ρ^{⊗n}_{BCR} ‖ Λ ⊗ id_{R^n}(ρ^{⊗n}_{BR}))`.

The limit exists (it is stated as a clause) and is at most the conditional mutual information. The
minimum ranges over all quantum channels `Λ : B^n → B^nC^n` (`regRate`); all quantities are base 2. -/
theorem proposition_3 {B C R : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype R] [DecidableEq R] (ρ : Matrix ((B × C) × R) ((B × C) × R) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) :
    ∃ L : EReal, Tendsto (fun n : ℕ => regRate ρ n) atTop (𝓝 L) ∧ L ≤ ((cmi ρ : ℝ) : EReal) := by sorry

end QCMIRecon
