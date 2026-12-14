-- Prove2me | Theorems.hex_5e.hex_da.Thm_TransvCZAlmostGood_proposition_5_5
-- name    : TransvCZAlmostGood.proposition_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:10.029946+00:00
-- url     : https://prove2.me/theorems/5edad6aa-15e1-5851-b622-7c3f1b51e4ba
-- title:
--   Proposition 5.5 — the transfer intertwines the cap product
-- statement:
--   Let $P:\tilde X\to X$ be a covering map of a finite regular cell complex, $\mathcal F,\mathcal G$ sheaves on $X$ over $\mathbb F_q$ ($q$ a power of $2$), and let the cap products on $X$ and $\tilde X$ be defined with compatible approximate inverses (5.16). For $\alpha\in C^p(X,\mathcal F)$ and $x\in C_{p+q}(X,\mathcal F\otimes\mathcal G)$,
--   $$T_\#(\alpha\frown x)=(P^\#\alpha)\frown(T_\#x).\tag{5.42}$$
--
--   Differences from the source:
--   - reading: covering map (Definition 5.1, topological) → IsCovering: the poset characterisation (5.3)–(5.4) with the cell structure induced through P (dimension preserved); reason: the paper states the equivalence for finite cell posets with the Alexandrov topology (p. 32–33)
--   - reading: cup/cap products on X and X̃ (each with some approximate inverse) → the approximate inverses on sd X and sd X̃ are compatible in the sense of (5.16); reason: the products depend on the choice of approximate inverse (p. 16) and the proof uses the compatibility of Proposition 5.3 (diagrams p. 36–37); without it the identity fails for unrelated choices
--   - generalization: finite regular cell complex (Definition 2.1) → regular cell poset `IsRegularCellPoset`: graded, even diamonds, two vertices per edge, closed cells F2-acyclic; reason: these are the properties of a regular CW face poset the paper uses (pp. 4, 12–14); every face poset of a finite regular cell complex satisfies them, so the Lean statement specializes to the source
--   - encoding: chains identified with cochains through a basis, F^T a transposed matrix → chains are dual vectors and F^T is the dual map; reason: basis-free form of the same identification (p. 6)
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Proposition 5.5, eq. (5.42), p. 37

import Mathlib
import Definitions.hex_ac.hex_c7.Def_TransvCZAlmostGood_Covering

namespace TransvCZAlmostGood

/-- Proposition 5.5: the transfer map intertwines the cap product, `T_#(α ⌢ x) = (P^#α) ⌢ (T_#x)`
(eq. (5.42)), for cap products defined with compatible approximate inverses on `X` and `X̃`
(eq. (5.16)). -/
theorem proposition_5_5 {Xt X : Type} [PartialOrder Xt] [Fintype Xt] [CellPoset Xt]
    [PartialOrder X] [Fintype X] [CellPoset X] (hX : IsRegularCellPoset X)
    {K : Type} [Field K] [Fintype K] [CharP K 2] (P : Xt → X) (hP : IsCovering P)
    (A : (SD X → K) →ₗ[K] (X → K)) (hA : IsApproxInverse A)
    (At : (SD Xt → K) →ₗ[K] (Xt → K)) (hAt : IsApproxInverse At)
    (hcomp : CompatibleApprox P hP.mono A At) (F G : PSheaf K X) (p q : ℕ)
    (α : Cochain F) (x : Chain (F.tensor G)) (hα : IsDeg p α) (hx : IsChainDeg (p + q) x) :
    transferSheafChain P hP.mono G (cellCap A p q F G α x) =
      cellCap At p q (F.pullback P hP.mono) (G.pullback P hP.mono)
        (pullCochain P hP.mono F α) (transferSheafChain P hP.mono (F.tensor G) x) := by sorry

end TransvCZAlmostGood
