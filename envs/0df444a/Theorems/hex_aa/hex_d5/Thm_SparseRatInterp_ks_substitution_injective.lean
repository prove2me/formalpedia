-- Prove2me | Theorems.hex_aa.hex_d5.Thm_SparseRatInterp_ks_substitution_injective
-- name    : SparseRatInterp.ks_substitution_injective
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T13:36:40.834816+00:00
-- url     : https://prove2.me/theorems/aad54f01-5f73-50ca-9f86-f300ee71bbac
-- title:
--   The KS substitution is injective on the sparse class at its original seed parameter
-- statement:
--   Fix the published KS substitution with its original parameter $m=(nds)^2>0$, an auxiliary prime $q\ge m$, and distinct interpolation nodes in the $y$ coordinate. Let $f$ and $g$ be two polynomials with at most $s$ monomials and individual degree at most $d$. If they give the same four-variable polynomial after the KS substitution, then $f=g$. The $z$-node list may be arbitrary, since the proof uses the slice with selector $w=1$.
-- source:
--   Aminadav Chuyoon and Amir Shpilka, Factoring Products of Sparse Irreducibles of Bounded Individual Degree via Rational Interpolation, STOC 2027 submission #569, §2.3, pp. 9–10 (manuscript SHA-256 c9be10484adf5a7b62d07456410fa5c7904939be0f95e880afa64aed54659a1d). Theorem 2.14 is the surrounding algorithmic result. This is the algebraic uniqueness statement, with a root-count proof at the same m. The generator is due to Klivans and Spielman.

import Mathlib
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Definitions.hex_29.hex_1f.Def_SparseRatInterp_Generator

open MvPolynomial SparseLowFactors.BoundedDeg

namespace SparseRatInterp

theorem ks_substitution_injective {F : Type} [Field F] (n s d q : ℕ)
    (hm : 0 < ksM n s d) (hq : q.Prime) (hmq : ksM n s d ≤ q)
    (α : Fin (ksM n s d) → F) (β : Fin n → F) (hα : Function.Injective α)
    (f g : MvPolynomial (Fin n) F) (hf : InP s d f) (hg : InP s d g)
    (heq : bind₁ (ksGen n (ksM n s d) q α β) f =
      bind₁ (ksGen n (ksM n s d) q α β) g) :
    f = g := by sorry

end SparseRatInterp
