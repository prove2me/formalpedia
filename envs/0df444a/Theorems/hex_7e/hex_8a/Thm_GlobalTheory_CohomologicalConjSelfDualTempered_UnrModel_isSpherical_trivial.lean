-- Prove2me | Theorems.hex_7e.hex_8a.Thm_GlobalTheory_CohomologicalConjSelfDualTempered_UnrModel_isSpherical_trivial
-- name    : GlobalTheory.CohomologicalConjSelfDualTempered.UnrModel.isSpherical_trivial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:45:54.906161+00:00
-- url     : https://prove2.me/theorems/7e8a3c8b-fae0-5dd4-8a62-ef73b6127c36
-- title:
--   Unr Model: is Spherical trivial
-- statement:
--   The Unr Model construction uses the is Spherical trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsTemperedGLOfHasSatGL.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsTemperedGLOfHasSatGL.lean#L40-L46

import Mathlib
import Definitions.hex_45.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CohomologicalCsdTemperedUnrOfFull
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_66.hex_66.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsTemperedGLOfHasSatGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CohomologicalConjSelfDualTempered GlobalTheory.CohomologicalConjSelfDualTempered.UnrModel
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.CohomologicalConjSelfDualTempered.UnrModel.isSpherical_trivial (n : ℕ) :
    GlobalTheory.SmGL.IsSpherical (1 : Representation ℂ (GL (Fin n) (w.adicCompletion E)) ℂ) := by sorry
