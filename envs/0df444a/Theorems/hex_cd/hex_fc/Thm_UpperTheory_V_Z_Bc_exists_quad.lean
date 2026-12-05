-- Prove2me | Theorems.hex_cd.hex_fc.Thm_UpperTheory_V_Z_Bc_exists_quad
-- name    : UpperTheory.V.Z.Bc.exists_quad
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:47:48.685258+00:00
-- url     : https://prove2.me/theorems/cdfc9e5e-ae3a-5a75-93d3-eb0a53ebd29b
-- title:
--   Bc: exists quad
-- statement:
--   The Bc construction uses the exists quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/BaseChangeUnits/ExistsQuad.lean#L5-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/BaseChangeUnits/ExistsQuad.lean#L5-L47

import Definitions.hex_e2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsAlgChar
import Definitions.hex_38.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_ExistsQuad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af

theorem UpperTheory.V.Z.Bc.exists_quad (L Ω : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] [Algebra L Ω]
    (η : G ℚ Ω →* ℤˣ) (c : G ℚ Ω) (hc : IsConjEl c) (hη : η c = -1) (hL : ∀ s : G L Ω, η (resG ℚ L Ω s) = 1) :
    ∃ K : IntermediateField ℚ L, Module.finrank ℚ K = 2 ∧ IsCMField K := by sorry
