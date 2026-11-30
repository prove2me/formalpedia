-- Prove2me | Theorems.hex_bf.hex_28.Thm_AgnosticTNS_Aux_S4B_lemma_4_6
-- name    : AgnosticTNS.Aux.S4B.lemma_4_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:17:04.059134+00:00
-- url     : https://prove2.me/theorems/bf289455-9672-5aeb-b7d9-2c326b97cdc1
-- title:
--   Lemma 4.6: rank bound $\operatorname{rank}\sigma_i\le r_i$ for subsystems
-- statement:
--   This is the rank bound for subsystems used by the realisable learner (Algorithm 2).
--
--   Let $G=([n],E)$ be a graph, $\chi\ge 1$, $d\ge 2$, and let $\mathcal L=(S_i,I_i,F_i)_{i=1}^L$ be a learning sequence for $G$. Let $|\psi\rangle\in\mathcal S_d(G,\chi)$ be a normalised tensor network state of bond dimension at most $\chi$. Consider any run of the iterative disentangling procedure along $\mathcal L$: residual sets $R_i$, active sets $M_i=F_i\cup\bigcup_{j\in I_i}R_j$, and, at every step with $|M_i|>p_i$, a unitary $\tilde U_i$ on $M_i$ followed by the projection of $M_i\setminus R_i$ onto $|0\rangle$. Let $K_{<i}$ be the cumulative postselection map built before step $i$ is processed, and
--   $$
--   \sigma_i=\operatorname{tr}_{[n]\setminus M_i}\big[K_{<i}|\psi\rangle\langle\psi|K_{<i}^{\dagger}\big].
--   $$
--   Then
--   $$
--   \operatorname{rank}(\sigma_i)\le r_i=\chi^{|\mathrm{cut}_G(S_i)|}.
--   $$
--
--   The bound says that the reduced state the learner must estimate at step $i$ has rank at most $r_i$, which is what lets it keep only the leading $r_i$ eigenvectors of the estimate.
--
--   **Formalization Note** A run is any `Run` valid for arbitrary parameters `p Λ` (`Run.IsValid p Λ`); Algorithm 2 is the case $p_i=q_i=\lceil\log_d r_i\rceil$, $\Lambda_i=r_i$. The paper's statement is about Algorithm 2, and the bound holds for every such run. $K_{<i}$ is `Run.Kupto p i`, $|\psi\rangle\langle\psi|$ is `vecMulVec ψ (star ψ)`, and the partial trace is `ptrace`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission), Lemma 4.6, Eqs. (4.52)-(4.53), pp.34-35

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
import Definitions.hex_2b.hex_c8.Def_AgnosticTNS_Run_Kupto
import Definitions.hex_1a.hex_ba.Def_AgnosticTNS_ptrace
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
open Matrix

namespace AgnosticTNS.Aux.S4B

theorem lemma_4_6 {n d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph (Fin n)) (χ : ℕ)
    (Ls : LearningSequence n) (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNSchi d G χ)
    (run : Run d n Ls) (p Λ : Fin Ls.L → ℕ) (hrun : run.IsValid p Λ) (i : Fin Ls.L) :
    (ptrace (Mset Ls run.R i)
      (run.Kupto p i.val * vecMulVec ψ (star ψ) * (run.Kupto p i.val)ᴴ)).rank ≤ rr G χ Ls i := by sorry

end AgnosticTNS.Aux.S4B
