-- Prove2me | Theorems.hex_9d.hex_38.Thm_P2M_LateralTheory_CohomologicalPurity_isoW___8ae79935d0eb
-- name    : P2M_LateralTheory_CohomologicalPurity_isoW___8ae79935d0eb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:06:56.519144+00:00
-- url     : https://prove2.me/theorems/9d38f034-c7ac-53f6-a1a2-9726ac6ef62a
-- title:
--   P2 M Lateral Theory Cohomological Purity iso W   8ae79935d0eb: P2 M Lateral Theory Cohomological Purity iso W   8ae79935d0eb
-- statement:
--   The P2 M Lateral Theory Cohomological Purity iso W   8ae79935d0eb construction uses the P2 M Lateral Theory Cohomological Purity iso W   8ae79935d0eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/ResLECompIsoOpenInfPreimageHomNaturality.lean#L103-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/ResLECompIsoOpenInfPreimageHomNaturality.lean#L103-L105

import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
import Definitions.hex_46.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_ResLECompIsoOpenInfPreimageHomNaturality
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

theorem P2M_LateralTheory_CohomologicalPurity_isoW___8ae79935d0eb {X : Scheme.{0}} (U V W : X.Opens) (e : W = U ⊓ V) :
    (isoW U V W e).hom ≫ (V.ι ⁻¹ᵁ U).ι ≫ V.ι = W.ι := by sorry

alias «LateralTheory».«CohomologicalPurity».«isoW_ι» := P2M_LateralTheory_CohomologicalPurity_isoW___8ae79935d0eb
