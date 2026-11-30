-- Prove2me | Theorems.hex_5c.hex_74.Thm_APSCounting893_Main_compatible_resultant_product
-- name    : APSCounting893.Main.compatible_resultant_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:03:13.965195+00:00
-- url     : https://prove2.me/theorems/5c744a04-be0f-5aa5-8bf9-91ff1bc71562
-- title:
--   Unrolled resultant product for compatible homogeneous systems
-- statement:
--   Let $K$ be an algebraically closed field of characteristic zero, and let $d_0,\ldots,d_N$ be positive integers. For each $0\le j\le N$, let $H^{(j)}=(H_{0,j},\ldots,H_{j,j})$ be homogeneous forms in $j+1$ variables, with $\deg H_{i,j}=d_i$. Assume the systems are compatible under setting the final variable to zero:
--   $$H_{i,j+1}(X_0,\ldots,X_j,0)=H_{i,j}(X_0,\ldots,X_j).$$
--   For $1\le j\le N$, let $P_j$ be a finite set of points, normalized by $p_j=1$, at which the first $j$ forms of $H^{(j)}$ vanish, with $|P_j|=\prod_{i<j}d_i$. Put
--   $$\beta=H_{0,0}(1),\qquad q_j=\prod_{p\in P_j}H_{j,j}(p).$$
--   Then the actual normalized resultants satisfy
--   $$\operatorname{Res}(H^{(N)})
--   =\beta^{\prod_{i=1}^{N}d_i}
--   \prod_{j=1}^{N}q_j^{\prod_{i=j+1}^{N}d_i}.$$
--   Empty products are one, so $N=0$ is included.
--
--   This is the unrolled Poisson recurrence used by the source's homotopy-resultant formula. The hypotheses concern the actual forms, their restrictions and their normalized common roots; no resultant factorization is assumed.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.6 and its proof by unrolling the Poisson recurrence, printed p. 35 (PDF p. 37), with Theorem 4.3, printed pp. 23–24, https://arxiv.org/pdf/2602.17904. This reusable compatible-system form specializes to the source homotopy systems. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.compatible_resultant_product
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (d : ℕ → ℕ) (N : ℕ)
    (H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) K)
    (P : (j : ℕ) → Finset (Fin (j+1) → K))
    (hd : ∀ i,i ≤ N → 0 < d i)
    (hHom : ∀ j,j ≤ N → ∀ i,(H j i).IsHomogeneous (d i.val))
    (hRestrict : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (H (j+1) i.castSucc)=H j i)
    (hCard : ∀ j,j < N → (P (j+1)).card=∏ i : Fin (j+1),d i.val)
    (hRoots : ∀ j,j < N → ∀ p ∈ P (j+1),
      p (Fin.last (j+1))=1 ∧ ∀ i : Fin (j+1),MvPolynomial.eval p (H (j+1) i.castSucc)=0) :
    homogeneousResultant (fun i : Fin (N+1)=>d i.val) (H N)=
      (MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^(∏ k ∈ Finset.range N,d (k+1))*
        ∏ j ∈ Finset.range N,
          (∏ p ∈ P (j+1),MvPolynomial.eval p (H (j+1) (Fin.last (j+1))))^
            (∏ k ∈ Finset.Ico (j+2) (N+1),d k) := by sorry
