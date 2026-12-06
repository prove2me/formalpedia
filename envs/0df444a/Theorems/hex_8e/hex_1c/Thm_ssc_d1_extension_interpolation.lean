-- Prove2me | Theorems.hex_8e.hex_1c.Thm_ssc_d1_extension_interpolation
-- name    : ssc_d1_extension_interpolation
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:31.95367+00:00
-- url     : https://prove2.me/theorems/8e1c7ed0-79eb-59a3-a656-c16f5381cc54
-- title:
--   Interpolation from the binary coordinate lifts over the coefficient ring
-- statement:
--   A degree-bounded polynomial over any nonzero commutative image algebra of the scalar extension is reconstructed exactly from its values at a sufficiently large subset of the binary lifts. This permits zero divisors in the target coefficient ring.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.1, interpolation over the truncated coefficient ring. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_71.hex_ca.Def_SscExtension
import Definitions.hex_c4.hex_60.Def_SscHermite

theorem ssc_d1_extension_interpolation {e : ℕ} (he : 0 < e) (p : ℕ) (f : Polynomial (Ssc.D1.Scalars p))
    (irr : Irreducible (f.map (Ssc.D1.reduction p))) (degree : (f.map (Ssc.D1.reduction p)).natDegree=e)
    {R : Type} [CommRing R] [Nontrivial R] [DecidableEq R] (φ : AdjoinRoot f →+* R)
    (samples : Finset (Fin e → Bool)) (F : Polynomial R) (values : R → R) :
    let point := fun word : Fin e → Bool => φ (AdjoinRoot.mk f (Ssc.D1.binaryPoint word))
    let nodes := samples.image point
    F.natDegree < samples.card →
    (∀ w ∈ samples, values (point w) = F.eval (point w)) →
    Ssc.D1.fromJets nodes (fun _ => 1) (fun t => Polynomial.C (values t)) = F := by sorry
