-- Prove2me | Theorems.hex_66.hex_72.Thm_CityLWE_public_gaussian
-- name    : CityLWE.public_gaussian
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-27T20:16:00.96535+00:00
-- url     : https://prove2.me/theorems/66727ad3-344d-4509-98eb-bd8ac7407766
-- title:
--   The Gaussian public marginal agrees with the published sampler
-- statement:
--   For every modulus, dimension, sample count, and real width, discarding the secret in the joint experiment with the platform’s modular Gaussian gives exactly the real branch of its published decision sampler.
-- source:
--   Cryptology City, Learning with errors, Assumption and Search LWE. https://cryptology.city/Assumptions/learning-with-errors Platform definition PPSLattice.lweSample.

import Definitions.hex_5d.hex_fd.Def_CityLWE_SearchExperiment
open PPSLattice

namespace CityLWE
theorem public_gaussian (q n m : ℕ) (w : ℝ) :
    (joint q n m (dGaussZq q w)).map Prod.snd = lweSample q n m w true := by sorry
end CityLWE
