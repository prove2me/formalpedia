-- Prove2me | Theorems.hex_b7.hex_ec.Thm_AgnosticTNS_Aux_APX_lemma_A_5
-- name    : AgnosticTNS.Aux.APX.lemma_A_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:43:25.897961+00:00
-- url     : https://prove2.me/theorems/b7ec4d7c-0494-5771-9ce8-e32e067cd08e
-- title:
--   Lemma A.5: rank bound for TTN residual subsystems
-- statement:
--   This is the rank bound for the active subsystems of the TTN learner.
--
--   Let $T$ be a tree on the vertex set $[n]$, rooted at a vertex $r$. Let $d\ge2$, $\chi\ge1$, and $\kappa=\max\{1,\lceil\log_d\chi\rceil\}$. For a vertex $u$, let $V_u$ be the vertex set of the rooted subtree $T_u$, consisting of the vertices whose path to $r$ passes through $u$, and let $\mathrm{ch}(u)$ be the set of children of $u$. Algorithm 6 (LearnTTN) processes the vertices from the leaves to the root. When it processes $u$, it forms
--   $$
--   M_u=\{u\}\cup\bigcup_{v\in\mathrm{ch}(u)}R_v .
--   $$
--   If $|M_u|\le\kappa$ it sets $R_u=M_u$. Otherwise it chooses $R_u\subseteq M_u$ with $u\in R_u$ and $|R_u|=\kappa$. It then picks a unitary $\tilde U_u$ on $M_u$ that maps the span of the $\chi$ leading eigenvectors of the tomography estimate $\hat\sigma_u$ into $|0\rangle_{Q_u}\otimes\mathcal H_{R_u}$, and projects $Q_u=M_u\setminus R_u$ onto $|0\rangle$. Equivalently, it is Algorithm 1 run along the learning sequence whose steps are the vertices in a leaves-to-root order, with $S_u=V_u$, $F_u=\{u\}$, $I_u=\mathrm{ch}(u)$, residual size $\kappa$ and retained rank $\chi$.
--
--   **Lemma A.5.** Let $|\psi\rangle\in\mathcal S_d(T,\chi)$ be a normalised tree tensor network state. Immediately before vertex $u$ is processed, let $K_{<u}$ be the cumulative postselection map built so far. Then
--   $$
--   \sigma_u=\operatorname{tr}_{[n]\setminus M_u}\big[K_{<u}|\psi\rangle\langle\psi|K_{<u}^\dagger\big]
--   \quad\text{satisfies}\quad \operatorname{rank}(\sigma_u)\le\chi .
--   $$
--
--   This bound lets each local unitary disentangle $Q_u$ (since $d^\kappa\ge\chi$). It also feeds the compression estimate (Corollary 4.4) in the correctness proof (Proposition A.6).
--
--   **Formalization Note** Steps are indexed by `Fin Ls.L`. The bijection `σ : Fin Ls.L ≃ Fin n` sends a step to the vertex it processes. The learning sequence is pinned down by `hF` ($F_u=\{u\}$), `hS` ($v\in S_u$ iff every walk from $v$ to $r$ visits $u$, i.e. $S_u=V_u$) and `hI` (the children of $u$ are the neighbours $v$ of $u$ with $v\in V_u$). The run is any `Run` with `Run.IsValid (fun _ => κ) (fun _ => χ)` that keeps $u\in R_u$ at compressing steps (`hR`). Any leaves-to-root processing order and any root are allowed, which includes the depth order and the degree-one root chosen in Algorithm 6. $K_{<u}$ is `run.Kupto (fun _ => κ) i` for the step `i` with `σ i = u`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Appendix A.2, Algorithm 6 (LearnTTN, p.72), Lemma A.5, Eqs. (A.49)-(A.50), pp.73-74

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
import Definitions.hex_2b.hex_c8.Def_AgnosticTNS_Run_Kupto
import Definitions.hex_1a.hex_ba.Def_AgnosticTNS_ptrace
open Matrix

namespace AgnosticTNS.Aux.APX

theorem lemma_A_5 {n d : ℕ} (hd : 2 ≤ d) (χ : ℕ) (hχ : 1 ≤ χ) (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (r : Fin n) (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNSchi d T χ)
    (κ : ℕ) (hκ : κ = max 1 (Nat.clog d χ)) (Ls : LearningSequence n) (σ : Fin Ls.L ≃ Fin n)
    (hF : ∀ i, Ls.F i = {σ i})
    (hS : ∀ i v, v ∈ Ls.S i ↔ ∀ w : T.Walk v r, σ i ∈ w.support)
    (hI : ∀ i j, j ∈ Ls.I i ↔ T.Adj (σ i) (σ j) ∧ ∀ w : T.Walk (σ j) r, σ i ∈ w.support)
    (run : Run d n Ls) (hrun : run.IsValid (fun _ => κ) (fun _ => χ))
    (hR : ∀ i, κ < (Mset Ls run.R i).card → σ i ∈ run.R i) (i : Fin Ls.L) :
    (ptrace (Mset Ls run.R i)
      (run.Kupto (fun _ => κ) i.val * vecMulVec ψ (star ψ) *
        (run.Kupto (fun _ => κ) i.val)ᴴ)).rank ≤ χ := by sorry

end AgnosticTNS.Aux.APX
