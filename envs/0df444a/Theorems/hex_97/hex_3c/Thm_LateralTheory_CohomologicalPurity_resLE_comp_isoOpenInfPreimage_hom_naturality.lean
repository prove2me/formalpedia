-- Prove2me | Theorems.hex_97.hex_3c.Thm_LateralTheory_CohomologicalPurity_resLE_comp_isoOpenInfPreimage_hom_naturality
-- name    : LateralTheory.CohomologicalPurity.resLE_comp_isoOpenInfPreimage_hom_naturality
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:06:56.377191+00:00
-- url     : https://prove2.me/theorems/973c9194-f053-5647-acee-0adbf317b75c
-- title:
--   Cohomological Purity: res LE comp iso Open Inf Preimage hom naturality
-- statement:
--   The Cohomological Purity construction uses the res LE comp iso Open Inf Preimage hom naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/ResLECompIsoOpenInfPreimageHomNaturality.lean#L107-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/ResLECompIsoOpenInfPreimageHomNaturality.lean#L107-L115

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

theorem LateralTheory.CohomologicalPurity.resLE_comp_isoOpenInfPreimage_hom_naturality {X' X : Scheme.{0}} (f : X' ⟶ X) (U V W : X.Opens) (U' V' W' : X'.Opens) (e : W = U ⊓ V)
    (e' : W' = U' ⊓ V') (h1 : W' ≤ f ⁻¹ᵁ W) (hV : V' ≤ f ⁻¹ᵁ V) (h3 : V'.ι ⁻¹ᵁ U' ≤ (f.resLE V V' hV) ⁻¹ᵁ (V.ι ⁻¹ᵁ U)) :
    sch.map (f.resLE W W' h1) ≫ sch.map (isoW U V W e).hom =
      sch.map (isoW U' V' W' e').hom ≫ sch.map ((f.resLE V V' hV).resLE (V.ι ⁻¹ᵁ U) (V'.ι ⁻¹ᵁ U') h3) := by sorry
