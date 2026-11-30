-- Prove2me | Theorems.hex_88.hex_db.Thm_AgnosticTNS_Aux_APX_lemma_A_1
-- name    : AgnosticTNS.Aux.APX.lemma_A_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:23:51.056716+00:00
-- url     : https://prove2.me/theorems/88dba562-e5d8-5a78-b9b5-a7b3614f4e3a
-- title:
--   Lemma A.1: rank bound for active MPS blocks
-- statement:
--   This is the rank bound for the active blocks of the sequential MPS learner.
--
--   Let $n\ge1$, $d\ge2$, $\chi\ge1$, and let $P_n$ be the path $1-2-\cdots-n$. Let $|\psi\rangle\in\mathcal S_d(P_n,\chi)$ be a normalised matrix product state of bond dimension $\chi$. Set
--   $$
--   \kappa=\max\{1,\lceil\log_d\chi\rceil\},\qquad m=\max\{n-\kappa,0\}.
--   $$
--   Algorithm 5 (LearnMPS) is the run of Algorithm 1 along the following learning sequence, with residual size $p_i=\kappa$ and retained rank $\Lambda_i=\chi$ at every step. For $n>\kappa$ there are $L=m$ steps. Step $i$ has active block
--   $$
--   M_i=\{i,i+1,\dots,i+\kappa\},
--   $$
--   so $S_i=\{1,\dots,i+\kappa\}$, $F_1=\{1,\dots,\kappa+1\}$, $F_i=\{i+\kappa\}$ for $i\ge2$, and $I_i=\{i-1\}$. At each step, qudit $i$ is projected onto $|0\rangle$ and the residual is $R_i=M_i\setminus\{i\}$. For $n\le\kappa$ there is a single non-compressing step with $S_1=F_1=[n]$; the algorithm then performs only the final tomography step. At step $i$, the cumulative postselection operation is $K_{i-1}=P_{i-1}U_{i-1}\cdots P_1U_1$. Here $\tilde U_i$ is unitary on $M_i$ and maps the span $W_i$ of the $\chi$ leading eigenvectors of the estimate $\hat\sigma_i$ into $|0\rangle_i\otimes(\mathbb C^d)^{\otimes\kappa}$. The operators are $U_i=\tilde U_i\otimes I$ and $P_i=|0\rangle\langle0|_i\otimes I$.
--
--   **Lemma A.1.** For every step $i$ of any admissible run, the subnormalised reduced state on the active block
--   $$
--   \sigma_i=\operatorname{tr}_{[n]\setminus M_i}\big[K_{i-1}|\psi\rangle\langle\psi|K_{i-1}^\dagger\big]
--   $$
--   has rank at most $\chi$.
--
--   This bound justifies keeping only $\chi$ eigenvectors per step. Since $d^\kappa\ge\chi$, it lets each local unitary disentangle qudit $i$, and it feeds the compression estimate (Lemma 4.3) in the correctness proof (Proposition A.2).
--
--   **Formalization Note** Vertices and steps are $0$-indexed: the paper's qudit $i$ is `i-1`, and step $i$ is `⟨i-1,_⟩`. The learning sequence is pinned down by `hL`, `hS`, `hF` and `hI`, with $L=\max\{n-\kappa,1\}$. The run is any `Run` with `Run.IsValid (fun _ => κ) (fun _ => χ)` whose compressing steps keep $R_i=M_i\setminus\{i\}$ (`hR`). $K_{i-1}$ is `run.Kupto (fun _ => κ) i`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Appendix A.1, Eq. (A.1), Algorithm 5 (LearnMPS, p.67), Lemma A.1, Eqs. (A.2)-(A.5), pp.66-68

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
import Definitions.hex_2b.hex_c8.Def_AgnosticTNS_Run_Kupto
import Definitions.hex_1a.hex_ba.Def_AgnosticTNS_ptrace
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
open Matrix

namespace AgnosticTNS.Aux.APX

theorem lemma_A_1 {n d : ℕ} (hd : 2 ≤ d) (χ : ℕ) (hχ : 1 ≤ χ)
    (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNSchi d (SimpleGraph.pathGraph n) χ)
    (κ : ℕ) (hκ : κ = max 1 (Nat.clog d χ)) (Ls : LearningSequence n)
    (hL : Ls.L = max (n - κ) 1)
    (hS : ∀ i, Ls.S i = Finset.univ.filter fun v : Fin n => v.val ≤ i.val + κ)
    (hF : ∀ i, Ls.F i = Finset.univ.filter fun v : Fin n =>
      if i.val = 0 then v.val ≤ κ else v.val = i.val + κ)
    (hI : ∀ i j, j ∈ Ls.I i ↔ j.val + 1 = i.val)
    (run : Run d n Ls) (hrun : run.IsValid (fun _ => κ) (fun _ => χ))
    (hR : ∀ i, κ < (Mset Ls run.R i).card →
      run.R i = (Mset Ls run.R i).filter fun v => i.val < v.val)
    (i : Fin Ls.L) :
    (ptrace (Mset Ls run.R i)
      (run.Kupto (fun _ => κ) i.val * vecMulVec ψ (star ψ) *
        (run.Kupto (fun _ => κ) i.val)ᴴ)).rank ≤ χ := by sorry

end AgnosticTNS.Aux.APX
