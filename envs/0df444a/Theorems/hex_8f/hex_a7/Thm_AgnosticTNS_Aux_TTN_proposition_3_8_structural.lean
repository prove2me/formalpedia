-- Prove2me | Theorems.hex_8f.hex_a7.Thm_AgnosticTNS_Aux_TTN_proposition_3_8_structural
-- name    : AgnosticTNS.Aux.TTN.proposition_3_8_structural
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:37:22.540836+00:00
-- url     : https://prove2.me/theorems/8fa71034-5918-57a5-b09d-366f5d6c3306
-- title:
--   Proposition 3.8 (structural part): the output of Algorithm 1 is a TTN with bonds $d^{s_i}$
-- statement:
--   This is the structural content of Proposition 3.8 (tree tensor network representation of the output of Algorithm 1). The polynomial-time printing clause of the proposition is not included.
--
--   Let $G=([n],E)$ be a graph, $d\ge 2$, $\chi\ge 1$, $\epsilon,\vartheta\in(0,1]$, and let $\mathcal L=(S_i,I_i,F_i)_{i=1}^L$ be a learning sequence. Consider any admissible run of Algorithm 1 with the parameters $p_i=\max\{1,\lceil\log_d\Lambda_i\rceil\}$ and $\Lambda_i=\lceil 64 r_i/\alpha^2\rceil$ of Section 3.2. Every choice of residual sets $R_i$, estimates $\hat\sigma_i$, top-eigenvector spans $W_i$, compression unitaries $\tilde U_i$, final estimate $\hat\tau$ and top eigenvector $|\hat\varphi\rangle$ is covered. Write $M_i=F_i\cup\bigcup_{j\in I_i}R_j$ for the active subsystems and $|\hat\psi\rangle=U_1^\dagger\cdots U_c^\dagger\big(|0\rangle_Q\otimes|\hat\varphi\rangle_{R_L}\big)$ for the output.
--
--   1. The residual sizes are $s_i:=|R_i|=\min\{|M_i|,p_i\}$, Eq. (3.60).
--   2. $|\hat\psi\rangle$ is a tree tensor network on the dependency tree of $\mathcal L$. Node $i$ carries the physical qudits $F_i$; the parent of node $i$ is the unique step $j$ with $i\in I_j$; for every non-root node $i$ the bond joining $i$ to its parent has dimension exactly $d^{s_i}$.
--   3. For every non-root node $i$,
--   $$
--   d^{s_i}\le d^{p_i}\le d\,\Big\lceil \frac{1024\,L^2 r_i}{\min\{\epsilon,\vartheta\}^2}\Big\rceil ,\qquad r_i=\chi^{|\mathrm{cut}_G(S_i)|},
--   $$
--   which is Eq. (3.61).
--   4. Let $T$ be a tree and let $\mathcal L$ be its rooted-subtree learning sequence for a root $\ell$ (one step per vertex, step $k$ introduces its vertex and covers the subtree below it). Then $|\hat\psi\rangle$ is a TTN on $T$ itself: node $v$ carries qudit $v$, the parent edges are exactly the edges of $T$, and there is one root. Every bond is at most $d\lceil 1024 n^2\chi/\min\{\epsilon,\vartheta\}^2\rceil$, which is Eq. (3.62).
--   5. For every tree $T$ on $n\ge1$ vertices, the product state $|0\rangle^{\otimes n}$ (the output after early termination) is a TTN on $T$ with all bond dimensions equal to one.
--
--   These facts show that the learner's output can be written as a TTN on the input tree with polynomially bounded bonds.
--
--   **Formalization Note** A TTN is `AgnosticTNS.TTN` with contraction `TTN.state`. The root's own bond index is summed over, so its dimension is unconstrained. Runs are the valid runs `Run.IsValid` at the parameters `pP`, `LambdaP`. The statement is verbatim the first, third and fourth conjuncts of `AgnosticTNS.proposition_3_8`. Its second conjunct, a polynomial-time map from `encRunData` to `encTTN`, is omitted: both encodings list entries in the order of `Fintype.equivFin`, which is an unspecified choice value.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States, STOC 2027 submission #1106 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1106.pdf), pp. 24–25, Proposition 3.8, Eqs. (3.60)–(3.62)

import Mathlib
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
import Definitions.hex_4e.hex_1b.Def_AgnosticTNS_Run_psiHat
import Definitions.hex_1c.hex_19.Def_AgnosticTNS_pP
import Definitions.hex_d8.hex_ca.Def_AgnosticTNS_LambdaP
import Definitions.hex_0f.hex_5c.Def_AgnosticTNS_TTN_state
import Definitions.hex_1c.hex_13.Def_AgnosticTNS_TTN_IsOn
import Definitions.hex_95.hex_26.Def_AgnosticTNS_IsRootedSubtreeSeq
open Matrix

namespace AgnosticTNS.Aux.TTN
theorem proposition_3_8_structural :
    (∀ {n d : ℕ} (G : SimpleGraph (Fin n)) (χ : ℕ) (Ls : LearningSequence n) (ε ϑ : ℝ)
        (run : Run d n Ls),
      1 ≤ n → 2 ≤ d → 1 ≤ χ → 0 < ε → ε ≤ 1 → 0 < ϑ → ϑ ≤ 1 →
      run.IsValid (pP d G χ Ls ε ϑ) (LambdaP G χ Ls ε ϑ) →
      (∀ i, (run.R i).card = min (Mset Ls run.R i).card (pP d G χ Ls ε ϑ i)) ∧
      (∃ D : TTN Ls.L n d, (∀ v i, D.site v = i ↔ v ∈ Ls.F i) ∧
        (∀ i j, D.parent i = some j ↔ i ∈ Ls.I j) ∧
        (∀ i, i ≠ Ls.root → D.bond i = d ^ (run.R i).card) ∧
        D.state = run.psiHat (pP d G χ Ls ε ϑ)) ∧
      ∀ i, i ≠ Ls.root → d ^ (run.R i).card ≤ d ^ pP d G χ Ls ε ϑ i ∧
        d ^ pP d G χ Ls ε ϑ i ≤ d * ⌈1024 * (Ls.L : ℝ) ^ 2 * rr G χ Ls i / min ε ϑ ^ 2⌉₊) ∧
    (∀ {n d : ℕ} (T : SimpleGraph (Fin n)) (χ : ℕ) (ℓ : Fin n) (Ls : LearningSequence n)
        (ε ϑ : ℝ) (run : Run d n Ls),
      1 ≤ n → 2 ≤ d → 1 ≤ χ → 0 < ε → ε ≤ 1 → 0 < ϑ → ϑ ≤ 1 → T.IsTree →
      IsRootedSubtreeSeq T ℓ Ls → run.IsValid (pP d T χ Ls ε ϑ) (LambdaP T χ Ls ε ϑ) →
      ∃ D : TTN n n d, D.IsOn T ∧
        (∀ v, D.parent v ≠ none → D.bond v ≤ d * ⌈1024 * (n : ℝ) ^ 2 * χ / min ε ϑ ^ 2⌉₊) ∧
        D.state = run.psiHat (pP d T χ Ls ε ϑ)) ∧
    ∀ {n d : ℕ} (T : SimpleGraph (Fin n)), 1 ≤ n → 2 ≤ d → T.IsTree →
      ∃ D : TTN n n d, D.IsOn T ∧ (∀ v, D.bond v = 1) ∧
        D.state = fun x => if ∀ v, (x v : ℕ) = 0 then 1 else 0 := by sorry
end AgnosticTNS.Aux.TTN
