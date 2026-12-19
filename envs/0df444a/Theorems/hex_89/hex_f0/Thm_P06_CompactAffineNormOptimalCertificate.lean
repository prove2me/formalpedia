-- Prove2me | Theorems.hex_89.hex_f0.Thm_P06_CompactAffineNormOptimalCertificate
-- name    : P06_CompactAffineNormOptimalCertificate
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T18:42:20.37894+00:00
-- url     : https://prove2.me/theorems/89f072c9-b386-51bc-a5ff-6d7935d590ed
-- title:
--   Compact affine norm with exact optimal certificate degree
-- statement:
--   For every n > 0, finite extension E/F2 of dimension n+1, and basis indexed by Fin(n+1), there are a shared-node F2 circuit c and polynomial q over F2 such that c computes q, q maps to the affine Frobenius norm over E, and c has at most (1+(n+1)(3+4(n+1)))(e+e(3+6e²)) nodes, e=[E:F2]. For p=q−1, p is nonzero and vanishes on Boolean inputs; a semantic Boolean-slot certificate S exists with total degree exactly n, and every such certificate has degree at least n. Basis selection is noncomputable, and there is no circuit-size, uniform construction, or computability claim for S.
-- source:
--   The compact coordinate compiler is rebuilt against the Boolean norm model. Its coefficient-descent premise is obtained from q in the public exact-degree theorem; injectivity identifies that q with the circuit polynomial. The certificate and lower bound are inherited from the public theorem.

import Definitions.hex_b3.hex_0d.Def_P06_AffineNormOptimalCombinedModel

theorem P06_CompactAffineNormOptimalCertificate {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E] {n : Nat} (hn : 0 < n) (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) : ∃ c : P06TwoTreeCircuit.FiniteDAG (Fin n) (ZMod 2), ∃ q : MvPolynomial (Fin n) (ZMod 2), MvPolynomial.map (algebraMap (ZMod 2) E) q = P06AffineBoolean.normPolynomial b ∧ c.eval (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin n) (ZMod 2)) MvPolynomial.X = q ∧ c.size ≤ (1 + (n + 1) * (3 + 4 * (n + 1))) * (Module.finrank (ZMod 2) E + Module.finrank (ZMod 2) E * (3 + 6 * (Module.finrank (ZMod 2) E * Module.finrank (ZMod 2) E))) ∧ let p : MvPolynomial (Fin n) (ZMod 2) := q - 1; p ≠ 0 ∧ Definitions.Def_P06BooleanLift.VanishesOnBooleanPoints p ∧ (∃ S : MvPolynomial (Definitions.Def_P06BooleanLift.SourceVars n) (ZMod 2), Definitions.Def_P06BooleanLift.IsCertificate p S ∧ S.totalDegree = n) ∧ (∀ T : MvPolynomial (Definitions.Def_P06BooleanLift.SourceVars n) (ZMod 2), Definitions.Def_P06BooleanLift.IsCertificate p T → n ≤ T.totalDegree) := by sorry
