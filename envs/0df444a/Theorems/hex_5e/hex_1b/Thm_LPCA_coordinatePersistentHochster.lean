-- Prove2me | Theorems.hex_5e.hex_1b.Thm_LPCA_coordinatePersistentHochster
-- name    : LPCA.coordinatePersistentHochster
-- status  : Proved
-- author  : @kaiyue
-- created : 2026-12-13T20:28:40.031413+00:00
-- url     : https://prove2.me/theorems/5e1bf7d1-0a3b-5842-91b3-a93d6eaec9c8
-- title:
--   Theorem 6.3 — coordinate-prime persistent Hochster formula
-- statement:
--   Let $k$ be any field, $V$ a finite vertex set with an injective rank $V\hookrightarrow\mathbb N$ (fixing Čech signs), $K$ a finite downward-closed complex on $V$, and $f$ a real face weight monotone on $K$, with levels $K^t=\{F\in K:f(F)\le t\}$ and persistence maps from $t$ to $s$ for $s\le t$ induced by the quotients $k[K^t]\to k[K^s]$. Fix $U\subseteq V$, $T=V\setminus U$, $\mathfrak p_U=(x_v:v\in T)$, a multidegree $a=(c;b)$ with $c=a|_U$ and $b=a|_T$, and $q\in\mathbb N$. Write $\mathcal H^q_{(c;b)}=\bigl(H^q_{\mathfrak p_U}(k[K^t])_{(c;b)}\bigr)_{t\in\mathbb R^{\mathrm{op}}}$ for the persistence module of actual degree-$(c;b)$ subspaces of the Ext-colimit local cohomology.
--
--   1. If $c\notin\mathbb N^U$ or $\operatorname{supp}_+(b)\neq\varnothing$, every value of $\mathcal H^q_{(c;b)}$ is zero.
--   2. Otherwise put $A=\operatorname{supp}_+(c)$, $\sigma=\operatorname{supp}_-(b)$ and $d=q-|\sigma|-1$. There is a natural isomorphism of $\mathbb R^{\mathrm{op}}$-indexed persistence modules
--   $$\mathcal H^q_{(c;b)}\cong\Bigl(\widetilde H^d\bigl((\operatorname{lk}_{K^t}(A\cup\sigma))_T;k\bigr)\Bigr)_{t},$$
--   where the right side has the restriction maps in reduced cohomology induced by inclusion and a void link contributes zero. Consequently, for all $s\le t$, the rank of $\mathcal H^q_{(c;b)}(t)\to\mathcal H^q_{(c;b)}(s)$ equals the rank of $\widetilde H^d\bigl((\operatorname{lk}_{K^t}(A\cup\sigma))_T;k\bigr)\to\widetilde H^d\bigl((\operatorname{lk}_{K^s}(A\cup\sigma))_T;k\bigr)$.
--
--   The restricted link $(\operatorname{lk}_{K^t}(A\cup\sigma))_T$ is the complex on $T$ of sets $F\subseteq T$ disjoint from $\sigma$ with $F\cup A\cup\sigma\in K^t$. For $U=\{i\}$ this is the persistent links–Hochster formula of Theorem 3.8 (with $A=\varnothing$ giving the deletion and $A=\{i\}$ the link).
-- source:
--   https://arxiv.org/abs/2609.02858v1, §6.2, Theorem 6.3 (Kaiyue He, Faisal Suwayyid, Guo-Wei Wei, Localized Persistent Commutative Algebra).

import Definitions.hex_4f.hex_3a.Def_LPCA_Solutions_LPCA_CoordinatePersistence_MinusOne20261025_Defs

set_option autoImplicit false

open LPCA

open CategoryTheory

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem LPCA.coordinatePersistentHochster (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f)
    (U : Finset V) (a : V → ℤ) (q : ℕ) :
    (((∃ v ∈ U, a v < 0) ∨ positiveSupport (a ∘ coordinateComplementEmbedding U) ≠ ∅) →
      ∀ t : OrderDual ℝ, Limits.IsZero
        ((supportCohomologyPiecePersistence k rank K f hf (coordinateCechSupport U) a q).obj t)) ∧
    ((∀ v ∈ U, 0 ≤ a v) → positiveSupport (a ∘ coordinateComplementEmbedding U) = ∅ →
      Nonempty (supportCohomologyPiecePersistence k rank K f hf (coordinateCechSupport U) a q ≅
        coordinateReducedPersistence k rank K f hf U (coordinatePositivePart U a)
          (negativeSupport (a ∘ coordinateComplementEmbedding U))
          ((q : ℤ) - ((negativeSupport (a ∘ coordinateComplementEmbedding U)).card : ℤ) - 1)) ∧
      ∀ (s t : ℝ) (hst : s ≤ t),
        Module.finrank k (LinearMap.range
          ((supportCohomologyPiecePersistence k rank K f hf (coordinateCechSupport U) a q).map
            (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).hom) =
        Module.finrank k (LinearMap.range
          ((coordinateReducedPersistence k rank K f hf U (coordinatePositivePart U a)
            (negativeSupport (a ∘ coordinateComplementEmbedding U))
            ((q : ℤ) - ((negativeSupport (a ∘ coordinateComplementEmbedding U)).card : ℤ) - 1)).map
            (homOfLE (show OrderDual.toDual t ≤ OrderDual.toDual s from hst))).hom)) := by sorry
