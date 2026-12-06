-- Prove2me | Theorems.hex_5a.hex_5e.Thm_ssc_d1_difference_grid
-- name    : ssc_d1_difference_grid
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:19.533803+00:00
-- url     : https://prove2.me/theorems/5a5e0c89-1382-5f9a-8058-b2d42f39f9ff
-- title:
--   Translation preserves the full distribution of nonzero grid differences
-- statement:
--   On the complete dyadic residue grid modulo $2^{a+1}$, the product of any multiplicative statistic over nonzero differences from a fixed node is independent of that node. In particular this applies to the dyadic content of the differences used when cancelling the Cauchy denominators.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.4, residues of grid differences. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

theorem ssc_d1_difference_grid {R : Type} [CommMonoid R] (a : ℕ) (t : ZMod (2^(a+1)))
    (weight : ZMod (2^(a+1)) → R) :
    (Finset.univ.erase t).prod (fun q => weight (t-q)) = (Finset.univ.erase 0).prod weight := by sorry
