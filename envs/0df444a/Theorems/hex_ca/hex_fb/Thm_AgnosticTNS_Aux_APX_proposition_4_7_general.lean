-- Prove2me | Theorems.hex_ca.hex_fb.Thm_AgnosticTNS_Aux_APX_proposition_4_7_general
-- name    : AgnosticTNS.Aux.APX.proposition_4_7_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:23:51.295919+00:00
-- url     : https://prove2.me/theorems/cafbb97e-b1ec-59a0-88f4-e41e9447a2ca
-- title:
--   Correctness of iterative disentangling with dominating retained ranks (Prop. 4.7 / A.2 / A.6)
-- statement:
--   This is the correctness guarantee of the iterative-disentangling learner (Algorithm 1) for arbitrary residual sizes and retained ranks, provided the retained ranks dominate the true ranks $r_i=\chi^{|\mathrm{cut}_G(S_i)|}$. It is the argument of Proposition 4.7, run with general parameters; Proposition A.2 (MPS) and Proposition A.6 (TTN) are instances of it.
--
--   Let $G=([n],E)$ be a graph, $d\ge2$, $\chi\in\mathbb N$, and let $\mathcal L=(S_i,I_i,F_i)_{i=1}^{L}$ be a learning sequence for $G$. Let $|\psi\rangle\in\mathcal S_d(G,\chi)$ be a normalised tensor network state, and $\rho=|\psi\rangle\langle\psi|$. Fix residual sizes $p_1,\dots,p_L$ and retained ranks $\Lambda_1,\dots,\Lambda_L$ with
--   $$
--   \chi^{|\mathrm{cut}_G(S_i)|}\le\Lambda_i\qquad(i=1,\dots,L).
--   $$
--   Consider any admissible run of Algorithm 1 with these parameters. At a compressing step ($|M_i|>p_i$), $W_i$ is a span of eigenvectors of the estimate $\hat\sigma_i$ for its $\Lambda_i$ largest eigenvalues, and the unitary $\tilde U_i$ maps $W_i$ into $|0\rangle_{Q_i}\otimes\mathcal H_{R_i}$, where $|R_i|=p_i$. At the end, $|\hat\phi\rangle$ is a normalised top eigenvector of the final estimate $\hat\tau$, and the output is
--   $$
--   |\hat\psi\rangle=U_1^\dagger\cdots U_c^\dagger\big(|0\rangle_Q\otimes|\hat\phi\rangle_{R_L}\big).
--   $$
--   Assume every Sub-Tomography call is $\eta$-accurate in trace norm, $\|\sigma_i-\hat\sigma_i\|_1\le\eta$ and $\|\tau-\hat\tau\|_1\le\eta$, for the true subnormalised reduced states $\sigma_i$ and $\tau$. If
--   $$
--   0\le\eta\le\frac1{8L},
--   $$
--   then
--   $$
--   \big\||\psi\rangle\langle\psi|-|\hat\psi\rangle\langle\hat\psi|\big\|_1\le2\sqrt{2L\eta}+4\sqrt\eta .
--   $$
--
--   **Formalization Note** The run is a `Run` satisfying `Run.IsValid p Λ`, and accuracy is `Run.IsAccurate p ρ (fun _ => η) η`. The output is `Run.psiHat p`, and $\|\cdot\|_1$ is `WildeQIT.traceNorm`. The domination hypothesis is `∀ i, rr G χ Ls i ≤ Λ i`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Proposition 4.7 and its proof, Eqs. (4.56)-(4.57), pp.35-36; used with general parameters in Proposition A.2 (Eqs. (A.10)-(A.31), pp.68-69) and Proposition A.6 (Appendix A.2, pp.73-75)

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
import Definitions.hex_76.hex_66.Def_AgnosticTNS_Run_IsAccurate
import Definitions.hex_4e.hex_1b.Def_AgnosticTNS_Run_psiHat
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
open Matrix

namespace AgnosticTNS.Aux.APX

theorem proposition_4_7_general {n d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph (Fin n)) (χ : ℕ)
    (Ls : LearningSequence n) (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / (8 * Ls.L))
    (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNSchi d G χ) (run : Run d n Ls)
    (p Λ : Fin Ls.L → ℕ) (hΛ : ∀ i, rr G χ Ls i ≤ Λ i) (hrun : run.IsValid p Λ)
    (hacc : run.IsAccurate p (vecMulVec ψ (star ψ)) (fun _ => η) η) :
    WildeQIT.traceNorm (vecMulVec ψ (star ψ) -
        vecMulVec (run.psiHat p) (star (run.psiHat p))) ≤
      2 * Real.sqrt (2 * Ls.L * η) + 4 * Real.sqrt η := by sorry

end AgnosticTNS.Aux.APX
