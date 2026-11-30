-- Prove2me | Theorems.hex_78.hex_31.Thm_AgnosticTNS_Aux_S4B_proposition_4_7
-- name    : AgnosticTNS.Aux.S4B.proposition_4_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:32:08.271305+00:00
-- url     : https://prove2.me/theorems/783177d9-fe77-59a7-b775-a2753f6c11b6
-- title:
--   Proposition 4.7: correctness of the realisable sequence learner
-- statement:
--   This is the correctness statement for the realisable sequence learner (Algorithm 2).
--
--   Let $G=([n],E)$ be a graph, $\chi\ge1$, $d\ge2$, and let $\mathcal L=(S_i,I_i,F_i)_{i=1}^{L}$ be a learning sequence for $G$. Set $r_i=\chi^{|\mathrm{cut}_G(S_i)|}$ and $q_i=\lceil\log_d r_i\rceil$. Let $|\psi\rangle\in\mathcal S_d(G,\chi)$ be a normalised tensor network state. Consider a run of Algorithm 2 on $|\psi\rangle$, that is, the iterative disentangling procedure with residual sizes $q_i$ and retained ranks $r_i$. At each nontrivial step $i$ (those with $|M_i|>q_i$), $W_i$ is the span of $r_i$ leading eigenvectors of the estimate $\hat\sigma_i$, and $\tilde U_i$ maps $W_i$ into $|0\rangle_{Q_i}\otimes\mathcal H_{R_i}$. At the end, $|\hat\phi\rangle$ is a normalised top eigenvector of the final estimate $\hat\tau$, and the output is
--   $$
--   |\hat\psi\rangle=U_1^\dagger\cdots U_c^\dagger\big(|0\rangle_Q\otimes|\hat\phi\rangle_{R_L}\big).
--   $$
--   Assume that every Sub-Tomography call succeeds with trace-norm error at most $\eta>0$:
--   $$
--   \|\sigma_i-\hat\sigma_i\|_1\le\eta \quad\text{and}\quad \|\tau-\hat\tau\|_1\le\eta,
--   $$
--   where $\sigma_i$ and $\tau$ are the true subnormalised reduced states. If
--   $$
--   \eta\le\frac{1}{8L},
--   $$
--   then
--   $$
--   \big\||\psi\rangle\langle\psi|-|\hat\psi\rangle\langle\hat\psi|\big\|_1\le 2\sqrt{2L\eta}+4\sqrt{\eta}.
--   $$
--
--   With $\eta=\epsilon^2/(128L)$ the right-hand side is at most $\epsilon$, so this is the accuracy guarantee behind the copy complexity of the realisable learner (Theorem 4.8).
--
--   **Formalization Note** Algorithm 2 is Algorithm 1 with $p_i=q_i=$ `Nat.clog d (rr G χ Ls i)` and $\Lambda_i=r_i=$ `rr G χ Ls i`. The run is any `Run` with `Run.IsValid` for these parameters; residual sets may be empty. The success of the tomography calls is `Run.IsAccurate` with $\gamma_i=\gamma_{\mathrm{fin}}=\eta$ for the state $\rho=|\psi\rangle\langle\psi|$ (`vecMulVec ψ (star ψ)`). The output $|\hat\psi\rangle$ is `Run.psiHat`, and $\|\cdot\|_1$ is `WildeQIT.traceNorm`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission), Section 4.3, Algorithm 2 (p.33) and Proposition 4.7, Eqs. (4.56)-(4.57), pp.35-36

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
import Definitions.hex_76.hex_66.Def_AgnosticTNS_Run_IsAccurate
import Definitions.hex_4e.hex_1b.Def_AgnosticTNS_Run_psiHat
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
open Matrix

namespace AgnosticTNS.Aux.S4B

theorem proposition_4_7 {n d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph (Fin n)) (χ : ℕ)
    (Ls : LearningSequence n) (η : ℝ) (hη0 : 0 < η) (hη : η ≤ 1 / (8 * Ls.L))
    (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNSchi d G χ) (run : Run d n Ls)
    (hrun : run.IsValid (fun i => Nat.clog d (rr G χ Ls i)) (rr G χ Ls))
    (hacc : run.IsAccurate (fun i => Nat.clog d (rr G χ Ls i)) (vecMulVec ψ (star ψ))
      (fun _ => η) η) :
    WildeQIT.traceNorm (vecMulVec ψ (star ψ) -
        vecMulVec (run.psiHat (fun i => Nat.clog d (rr G χ Ls i)))
          (star (run.psiHat (fun i => Nat.clog d (rr G χ Ls i))))) ≤
      2 * Real.sqrt (2 * Ls.L * η) + 4 * Real.sqrt η := by sorry

end AgnosticTNS.Aux.S4B
