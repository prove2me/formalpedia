-- Prove2me | Theorems.hex_67.hex_48.Thm_MajorityDepthThree_Exact_Glue_weak_duality
-- name    : MajorityDepthThree.Exact.Glue.weak_duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:02.835491+00:00
-- url     : https://prove2.me/theorems/6748a778-1342-48a6-a637-6fbf8f5f2b8a
-- title:
--   Weak duality: $Z(F,R)\le C_H(R,(2R)^{-1})$
-- statement:
--   Let $F$ be a valid CNF of width at most three on $V$ (signed literals allowed), $H$ its positive part, and $R>0$. With $Q=(2R)^{-1}$,
--
--   $$Z(F,R)=\sum_{U\in M(F)}R^{|U|}\ \le\ C_{\mathcal T(H)}(R,Q),$$
--
--   where $M(F)$ is the family of inclusion-minimal satisfying sets of $F$ and $\mathcal T(H)$ is the family of transversals of $H$ on $V$. This is the chain $Z(F,r)\le D_H\le C_H$ of Section 4.1 (only weak duality is needed); it follows from Lemma 4.1 by multiplying each covering constraint and summing.
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, pp.11-12, Section 4.1 (DLP-1), (DLP-2), (C), (P)

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Glue

theorem weak_duality {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hw : Width 3 F) (R : ℝ) (hR : 0 < R) :
    partitionSum V F R ≤ coverValue (transversals V (positivePart F)) R (2 * R)⁻¹ := by sorry

end MajorityDepthThree.Exact.Glue
