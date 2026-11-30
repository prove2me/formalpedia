-- Prove2me | Theorems.hex_74.hex_c8.Thm_LateralTheory_CohomologicalPurity_opIso_hom
-- name    : LateralTheory.CohomologicalPurity.opIso_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:42:48.092271+00:00
-- url     : https://prove2.me/theorems/74c813e0-cca7-5ba7-a38b-138a64af7bf4
-- title:
--   Cohomological Purity: op Iso hom
-- statement:
--   The Cohomological Purity construction uses the op Iso hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContBasicPfR.lean#L18-L21

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.opIso_hom {R : CommRingCat.{0}} (g : R) (U : (Spec R).Opens)
    (hU : U = PrimeSpectrum.basicOpen g) :
    (opIso g U hU).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) = U.ι := by sorry
