-- Prove2me | Theorems.hex_bf.hex_63.Thm_OptLindbladSim_lemma_2_1
-- name    : OptLindbladSim.lemma_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:54.855623+00:00
-- url     : https://prove2.me/theorems/bf634d77-36eb-53b1-8bbb-598cf74f1af7
-- title:
--   Lemma 2.1 — rational CPTP step: W_δ is an isometry, Φ_δ(ρ) = N_δρN_δ† + Tr_E(J_δρJ_δ†), Φ_δ is CPTP
-- statement:
--   For every Hermitian $H$ on a finite-dimensional $\mathcal H_S$, all jump operators $L_1,\dots,L_m$ and every step $\delta\ge0$, the map $W_\delta\psi=|0\rangle_E\otimes N_\delta\psi+J_\delta\psi$ ($N_\delta=(I-\delta K/2)R_\delta$, $J_\delta=\sqrt\delta BR_\delta$, $R_\delta=(I+\delta K/2)^{-1}$, $K=iH+\frac12B^\dagger B$) is an isometry, $\Phi_\delta(\rho)=\operatorname{Tr}_E(W_\delta\rho W_\delta^\dagger)=N_\delta\rho N_\delta^\dagger+\operatorname{Tr}_E(J_\delta\rho J_\delta^\dagger)$ for every $\rho$ (24), and $\Phi_\delta$ is CPTP.
--
--   Differences from the source:
--   - generalization: H_S = (ℂ²)^{⊗s} → an arbitrary finite index type ι; reason: the lemma is linear algebra on H_S; s qubits is the instance ι = Bits s
--   - encoding: δ = t/J, a time step (t ≥ 0) → a real parameter δ ≥ 0; reason: every δ ≥ 0 is t/J for t = Jδ ≥ 0; the item states no bound on δ beyond the one printed
--   - encoding: "Φ_δ is CPTP" → channel (Φ_δ): a finite Kraus family {K_i} with Σ K_i†K_i = I and Φ_δ(X) = Σ K_i X K_i† for every X; reason: in finite dimension this is equivalent to complete positivity and trace preservation
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Lemma 2.1, p. 11

import Definitions.hex_7c.hex_d1.Def_OptLindbladSim_RationalStep

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- Lemma 2.1 (Rational CPTP step), arXiv:2609.18757v2, p. 11: for Hermitian `H`, any jump
operators and every step `δ ≥ 0`, `W_δ` is an isometry, `Φ_δ(ρ) = N_δρN_δ† + Tr_E(J_δρJ_δ†)` (24),
and `Φ_δ` is CPTP. -/
theorem lemma_2_1 {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (H : Op ι) (L : Fin m → Op ι)
    (hH : H.IsHermitian) (δ : ℝ) (hδ : 0 ≤ δ) :
    IsIsometry (Wdel δ H L) ∧
      (∀ ρ : Op ι, Phi δ H L ρ =
        Ndel δ H L * ρ * (Ndel δ H L)ᴴ + traceE (Jdel δ H L * ρ * (Jdel δ H L)ᴴ)) ∧
      channel (Phi δ H L) := by sorry

end OptLindbladSim
