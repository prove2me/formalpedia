-- Prove2me | Theorems.hex_5c.hex_2f.Thm_GlobalTheory_PDForm_eq_of_spMap_eq
-- name    : GlobalTheory.PDForm.eq_of_spMap_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T09:40:53.777957+00:00
-- url     : https://prove2.me/theorems/5c2f4406-a04c-5e87-91ab-7b044bad6693
-- title:
--   PDForm: eq of sp Map eq
-- statement:
--   The PDForm construction uses the eq of sp Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomSpecPointsLevels.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomSpecPointsLevels.lean#L22-L23

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_69.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltrationIdealLeMapOfIsDPMorphism
import Definitions.hex_25.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSectionsMonoReductionAffineInf
import Definitions.hex_f1.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomSpecPointsLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm

theorem GlobalTheory.PDForm.eq_of_spMap_eq {A C : Type} [CommRing A] [CommRing C] {g g' : A →+* C} (h : spMap g = spMap g') : g = g' := by sorry
