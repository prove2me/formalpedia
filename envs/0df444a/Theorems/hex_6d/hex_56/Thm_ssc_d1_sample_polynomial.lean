-- Prove2me | Theorems.hex_6d.hex_56.Thm_ssc_d1_sample_polynomial
-- name    : ssc_d1_sample_polynomial
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:52.52766+00:00
-- url     : https://prove2.me/theorems/6d56bb73-344c-5df9-9e48-404f4fdebabf
-- title:
--   The actual finite-ring samples evaluate the integral local jets
-- statement:
--   At every shifted node the actual port deformation evaluates a degree-bounded integral polynomial at every sample. Recovering with the reductions of those same polynomials gives every coordinate of the parent contraction.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, recursion with dense arrays. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_86.hex_3d.Def_SscSampleValue

theorem ssc_d1_sample_polynomial {a M : ℕ} (u p ell : ℕ) (hu : 0<u) (uM : u≤M) (f : Polynomial ℤ) (mon : f.Monic)
    (b : Ssc.D1.Grid a) (slot : Fin M → Fin M → Option (Ssc.D1.Grid a)) (diag : ∀ i j, slot i j=some b ↔ i=j)
    (left right : (Fin M → Bool) → Ssc.D1.integralTower f ell) :
    let v := Ssc.D1.nodePrecision u M p
    let reduce := fun q => Ssc.D1.towerTransfer (Ssc.D1.residueHom q) f ell
    let active := (Finset.univ.erase 0).filter (fun s : Ssc.D1.Grid a => 0 < (3*M+u-1)/u*(u-Ssc.D1.gridLevel s))
    ∃ jets : Ssc.D1.Grid a → Polynomial (Ssc.D1.integralTower f ell),
      (∀ s, (jets s).natDegree≤M*(2*2^a-1) ∧ ∀ z,
        Ssc.D1.sampleValue u p ell f b slot left right s z=((jets s).map (reduce (v s))).eval z) ∧
      ∀ values : ∀ s, Polynomial (Ssc.D1.modularTower f ell (v s)),
        (∀ s∈active, values s=(jets s).map (reduce (v s))) → ∀ j i,
        Ssc.D1.recoverResidues u M p (Ssc.D1.centeredGridRep b) (Ssc.D1.readJetResidues u M p ell mon values j i)=
          Ssc.D1.towerCoordinate (mon.map _) ell (reduce p (Finset.univ.sum (fun x => left x*right x))) j i := by sorry
