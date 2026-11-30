-- Prove2me | Theorems.hex_db.hex_26.Thm_RSGPaper_thm_6_1_coarse_forms
-- name    : RSGPaper.thm_6_1_coarse_forms
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-29T00:12:52.584822+00:00
-- url     : https://prove2.me/theorems/db26b898-d3ef-5979-8616-73b5cb0b8d7e
-- title:
--   Primitive structural classification: the three coarse forms
-- statement:
--   Let $G$ be a connected finite graph with at least one edge carrying a primitive full system, with vertex operation $x\triangleright y=s_x(y)$. Then
--
--   1. the operation is isomorphic to one of
--      - the affine operation $x\triangleright y=2x-y$ on $\mathbb F_p^d$, with $p$ an odd prime and $d\ge1$;
--      - the core $x\triangleright y=xy^{-1}x$ on a nonabelian finite simple group $T$;
--      - $Q(T,a)^k$ for a nonabelian finite simple group $T$, a nonidentity involutive automorphism $a$ and $k\ge1$, where $Q(T,a)$ is $(tC)\triangleright(uC)=t\,a(t^{-1}u)C$ on $T/C$, $C=C_T(a)$; and if $k\ge2$, some two $T$-conjugates of $a$ have trivial common stabilizer in $T$;
--   2. no two of the three forms hold simultaneously;
--   3. in the third form $k$ is determined, $T$ is determined up to isomorphism, and for two presentations $Q(T,a)^k\cong Q(T',a')^{k'}$ there is an isomorphism $\varphi:T\to T'$ under which $a'$ is $\operatorname{Aut}(T')$-conjugate to $\varphi a\varphi^{-1}$.
--
--   This is the discrete analogue of the first step of Cartan's classification.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Theorem 6.1, items 1–3 and last two sentences (p. 12)

import Definitions.hex_c8.hex_d3.Def_rsg_paper_primitive

open RSGRecognition

namespace RSGPaper

theorem thm_6_1_coarse_forms {V : Type} [Finite V] (G : SimpleGraph V) (hconn : G.Connected)
    (hedge : G.edgeSet.Nonempty) (σ : Index G → GraphAut G) (hσ : IsPrimitiveSystem G σ) :
    (FormAffine (vertexOp σ) ∨ FormCore (vertexOp σ) ∨
      ∃ (T : Type) (_ : Group T) (a : MulAut T) (k : ℕ), IsClassForm (vertexOp σ) T a k ∧
        (2 ≤ k → HasTrivialPairStabilizer T a)) ∧
    ¬ (FormAffine (vertexOp σ) ∧ FormCore (vertexOp σ)) ∧
    ¬ (FormAffine (vertexOp σ) ∧ FormClass (vertexOp σ)) ∧
    ¬ (FormCore (vertexOp σ) ∧ FormClass (vertexOp σ)) ∧
    ∀ (T : Type) [Group T] (a : MulAut T) (k : ℕ) (T' : Type) [Group T'] (a' : MulAut T')
      (k' : ℕ), IsClassForm (vertexOp σ) T a k → IsClassForm (vertexOp σ) T' a' k' →
        k = k' ∧ ∃ (φ : T ≃* T') (β : MulAut T'),
          a' = β * (φ.symm.trans (a.trans φ)) * β⁻¹ := by sorry

end RSGPaper
