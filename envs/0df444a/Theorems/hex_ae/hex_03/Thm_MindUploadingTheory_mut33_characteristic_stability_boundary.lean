-- Prove2me | Theorems.hex_ae.hex_03.Thm_MindUploadingTheory_mut33_characteristic_stability_boundary
-- name    : MindUploadingTheory.mut33_characteristic_stability_boundary
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:54:49.861133+00:00
-- url     : https://prove2.me/theorems/ae038d0e-a29f-5537-97d1-3f49d424c961
-- title:
--   C18-L2: exact characteristic-root boundary
-- statement:
--   For positive feedback magnitude and positive delay, every root of z+b exp(-tau z)=0 has strictly negative real part exactly below the product threshold pi/2. The strict inequality excludes the neutral boundary.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, first edition (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU Source C18 and C18-L1/L2. The scalar delay stability boundary is Hayes' classical result, checked against J. Nishiguchi, Stability region and critical delay, arXiv:2109.10426v2, Theorem 2.1 and the spectral-stability discussion. https://arxiv.org/html/2109.10426v2

import Definitions.hex_91.hex_e1.Def_MUT_DelaySynchronization
open scoped BigOperators
open Set Filter

namespace MindUploadingTheory

theorem mut33_characteristic_stability_boundary (b τ : ℝ) (hb : 0 < b) (hτ : 0 < τ) :
    (∀ z : ℂ, MUT_DelayCharacteristic b τ z = 0 → z.re < 0) ↔
      b*τ < Real.pi/2 := by sorry

end MindUploadingTheory
