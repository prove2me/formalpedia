-- Prove2me | Theorems.hex_9f.hex_6c.Thm_BPQMLDPC_lemma_18
-- name    : BPQMLDPC.lemma_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:25.814119+00:00
-- url     : https://prove2.me/theorems/9f6c35c0-ec8c-51e9-9349-6cc7368b18d4
-- title:
--   Lemma 18 — for heralded mixtures $\{\Pi_j\otimes I\}$ is optimal, $P_{\rm err}(W_H)=\sum_xp_xP_{\rm err}(W_x)$, $F^2/4\le P_{\rm err}\le(q-1)F$
-- statement:
--   Let $q$ be prime and $W_H(j)=\sum_{x\in X}p_x|\psi^{\lambda_x}_j\rangle\langle\psi^{\lambda_x}_j|\otimes|x\rangle\langle x|$ a heralded mixture in the canonical form of Definition 17 ($X$ finite, $p$ a probability vector, canonical states of Eq. (2) for admissible eigen lists $\lambda_x$), with uniform input. Then
--   1. $\{\Pi_j\otimes I\}_j$ is a POVM and no POVM has a larger success probability;
--   2. the optimal error satisfies $P_{\rm err}(W_H)=\sum_xp_xP_{\rm err}(W_x)$ (Eq. (9)), $P_{\rm err}(W_x)$ the PGM error of the component;
--   3. $F(W_H)^2/4\le P_{\rm err}(W_H)\le(q-1)F(W_H)$;
--   4. for every map $V$ that is an isometry on the support of $W_H$, the measurement $\{V(\Pi_j\otimes I)V^\dagger\}$ (completed off the support) is a POVM attaining the optimal success probability of $W'_H(j)=VW_H(j)V^\dagger$.
--
--   Differences from the source:
--   - encoding: q prime, [q] identified with F_q → q : ℕ with `q.Prime`, symbols in `ZMod q`; reason: the paper's standing assumption (Section 2.1, p. 5); same instances
--   - encoding: Perr(W) of a heralded mixture / tree channel → `optErr`, 1 − the supremum over all POVMs of the uniform-prior success probability; reason: Lemma 18 identifies the paper's Perr with the optimal error, attained by the PGM
--   - encoding: W_H in the canonical form of Definition 17 → `canonHerald p λ`: components are the canonical states of Eq. (2) on ℂ^q, herald register ℂ^X with its standard basis; reason: Definition 17's canonical representation
--   - encoding: isometrically equivalent realization W'_H = V W_H V†, optimal measurement on the support of W'_H → V a partial isometry (VV†V = V) with V†V W_H(j) = W_H(j); the transported PGM completed by adding I − VV† to outcome 0; reason: Definition 2's isometry on the output support; the completion is orthogonal to the support and does not change any success probability
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Lemma 18, p. 12

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Lemma 18, p. 12: for a heralded mixture in the canonical form of
Definition 17, `W_H(j) = Σ_x p_x |ψ^{λ_x}_j⟩⟨ψ^{λ_x}_j| ⊗ |x⟩⟨x|` (canonical states of Eq. (2),
finite herald alphabet `X`), with uniform input:
(a) the measurement `{Π_j ⊗ I}` is optimal (it is a POVM and no POVM has larger success probability);
(b) `Perr(W_H) = Σ_x p_x Perr(W_x)` (Eq. (9));
(c) `F(W_H)²/4 ≤ Perr(W_H) ≤ (q − 1)F(W_H)`;
(d) for an isometric realization `W'_H(j) = V W_H(j) V†`, the measurement `{V(Π_j ⊗ I)V†}` (completed
off the support of `W'_H`) is optimal for `W'_H`. -/
theorem lemma_18 {q : ℕ} [NeZero q] (hq : q.Prime) {X : Type} [Fintype X] [DecidableEq X]
    (p : X → ℝ) (lam : X → ZMod q → ℝ) (hp : IsProbVec p) (hlam : ∀ x, IsEigenListVec (lam x)) :
    (IsPOVMq (pgmHerald q X) ∧
      ∀ N : ZMod q → Matrix (ZMod q × X) (ZMod q × X) ℂ, IsPOVMq N →
        succProb N (canonHerald p lam) ≤ succProb (pgmHerald q X) (canonHerald p lam)) ∧
    optErr (canonHerald p lam) = ∑ x, p x * pgmErr (pureChan (canonState (lam x))) ∧
    (chanFid (canonHerald p lam) ^ 2 / 4 ≤ optErr (canonHerald p lam) ∧
      optErr (canonHerald p lam) ≤ ((q : ℝ) - 1) * chanFid (canonHerald p lam)) ∧
    ∀ (ι' : Type) [Fintype ι'] [DecidableEq ι'] (V : Matrix ι' (ZMod q × X) ℂ),
      V * Vᴴ * V = V → (∀ j, Vᴴ * V * canonHerald p lam j = canonHerald p lam j) →
        IsPOVMq (pgmTransported V) ∧
          succProb (pgmTransported V) (fun j => V * canonHerald p lam j * Vᴴ) =
            optSucc (fun j => V * canonHerald p lam j * Vᴴ) := by sorry

end BPQMLDPC
