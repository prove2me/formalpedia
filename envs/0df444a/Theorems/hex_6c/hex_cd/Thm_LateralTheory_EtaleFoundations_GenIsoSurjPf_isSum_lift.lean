-- Prove2me | Theorems.hex_6c.hex_cd.Thm_LateralTheory_EtaleFoundations_GenIsoSurjPf_isSum_lift
-- name    : LateralTheory.EtaleFoundations.GenIsoSurjPf.isSum_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:31:40.436522+00:00
-- url     : https://prove2.me/theorems/6ccd591e-4d93-578f-983d-5e7447253854
-- title:
--   Gen Iso Surj Pf: is Sum lift
-- statement:
--   The Gen Iso Surj Pf construction uses the is Sum lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingSectionsLocallyFiniteSums.lean#L110-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairingSectionsLocallyFiniteSums.lean#L110-L137

import Definitions.hex_1c.hex_b3.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorMapIsIsoOfInjSurj
import Definitions.hex_56.hex_59.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairingSectionsLocallyFiniteSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.GenIsoSurjPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.GenIsoSurjPf.isSum_lift {F G T : Shv R} (μ : Pair (sgl F) (sgl G) (sgl T)) (V : Scheme.{0})
    (x : Tens (sgl F) (sgl G) V 0) : IsSum μ V (μ.lift V 0 x) := by sorry
