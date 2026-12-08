-- Prove2me | Theorems.hex_b4.hex_ca.Thm_CityGSW_lhl_matrix
-- name    : CityGSW.lhl_matrix
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:33:03.664857+00:00
-- url     : https://prove2.me/theorems/b4cac52b-d81d-55f3-9cae-8eb0f81e1c96
-- title:
--   Leftover hash lemma for a binary matrix over $\mathbb{Z}_{2^k}$
-- statement:
--   Let $q=2^k$, $k,m\ge0$, and let $\iota,\kappa$ be finite sets. For $A$ uniform in $\mathbb{Z}_q^{\iota\times m}$, $R$ uniform in $\{0,1\}^{m\times\kappa}$ and $U$ uniform in $\mathbb{Z}_q^{\iota\times\kappa}$, $$\mathrm{SD}\bigl((A,AR),\,(A,U)\bigr)\le|\kappa|\cdot\tfrac12\sqrt{q^{|\iota|}/2^m},$$ where $\mathrm{SD}(X,Y)=\tfrac12\sum_z|\Pr[X=z]-\Pr[Y=z]|$.
-- source:
--   cf. C. Gentry, A. Sahai, B. Waters, Homomorphic Encryption from Learning with Errors: Conceptually-Simpler, Asymptotically-Faster, Attribute-Based, CRYPTO 2013, https://eprint.iacr.org/2013/340 (security proof); O. Regev, On Lattices, Learning with Errors, Random Linear Codes, and Cryptography, STOC 2005 / J. ACM 2009, https://arxiv.org/abs/2401.03703 (leftover-hash step in the security proof of the cryptosystem) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_1b.hex_5d.Def_CityGSW

namespace CityGSW

open Matrix

/-- **Leftover hash lemma for a binary matrix** (cf. Gentry–Sahai–Waters 2013; Regev 2005):
for uniform `A ∈ ℤ_q^{ι × m}` and uniform `R ∈ {0,1}^{m × κ}`, the pair `(A, A R)` is within
statistical distance `|κ| · (1/2) · √(q^|ι| / 2^m)` of uniform, `q = 2^k`. The same fact as
`CityGadget.lhl_matrix`, restated for arbitrary finite index types `ι`, `κ`. -/
theorem lhl_matrix (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (k m : ℕ) :
    sd (fun w : Matrix ι (Fin m) (Zq k) × Matrix (Fin m) κ Bool => (w.1, w.1 * bmat k w.2))
        (fun w : Matrix ι (Fin m) (Zq k) × Matrix ι κ (Zq k) => w) ≤
      (Fintype.card κ : ℝ) *
        ((1 / 2) * Real.sqrt (((2 : ℝ) ^ k) ^ Fintype.card ι / 2 ^ m)) := by sorry

end CityGSW
