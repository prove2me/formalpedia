-- Prove2me | Theorems.hex_ad.hex_d6.Thm_GlobalTheory_Cris_SmallDescent_exists_isLoc
-- name    : GlobalTheory.Cris.SmallDescent.exists_isLoc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:56:37.075952+00:00
-- url     : https://prove2.me/theorems/add6dc32-1d8b-4f7d-9bba-7c1b092d9230
-- title:
--   Small Descent: exists is Loc
-- statement:
--   The Small Descent construction uses the exists is Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallDescentH1Surjective.lean#L22-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallDescentH1Surjective.lean#L22-L81

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.SmallDescent
variable {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} {X : Scheme.{0}}
  {s : X ⟶ Sp R}

theorem GlobalTheory.Cris.SmallDescent.exists_isLoc (T : Thick κ s) (x : T.B) : ∃ (L : Thick κ s) (ι : T ⟶ L), IsLoc ι x := by sorry
