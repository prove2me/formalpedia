-- Prove2me | Theorems.hex_93.hex_e7.Thm_P2M_GlobalTheory_AmpleSpreadAt_exists_basicOpen_le__0271370c8c4c
-- name    : P2M_GlobalTheory_AmpleSpreadAt_exists_basicOpen_le__0271370c8c4c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:06:10.423809+00:00
-- url     : https://prove2.me/theorems/93e727cb-f0b7-51b4-b326-0c6cce922954
-- title:
--   P2 M Global Theory Ample Spread At exists basic Open le  0271370c8c4c: P2 M Global Theory Ample Spread At exists basic Open le  0271370c8c4c
-- statement:
--   The P2 M Global Theory Ample Spread At exists basic Open le  0271370c8c4c construction uses the P2 M Global Theory Ample Spread At exists basic Open le  0271370c8c4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelativeAmpleSpreadFromLocalization.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelativeAmpleSpreadFromLocalization.lean#L108-L111

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_71.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsAffineOpenPreimageBasicOpen
import Definitions.hex_1c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeAmpleSpreadFromLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open TopologicalSpace
open GlobalTheory GlobalTheory.AmpleSpreadAt
open GlobalTheory.SecSpread GlobalTheory.LBGerm
variable {R : Type} [CommRing R] {q : PrimeSpectrum R}
  {X X' : Scheme.{0}} {p : X ⟶ Sp R} {φ : X' ⟶ X} {π : X' ⟶ Sp (Localization.AtPrime q.asIdeal)}

theorem P2M_GlobalTheory_AmpleSpreadAt_exists_basicOpen_le__0271370c8c4c {x : Sp R} {V : (Sp R).Opens} (hV : x ∈ V) :
    ∃ f : R, x ∈ (PrimeSpectrum.basicOpen f : (Sp R).Opens) ∧ (PrimeSpectrum.basicOpen f : (Sp R).Opens) ≤ V := by sorry

alias «GlobalTheory».«AmpleSpreadAt».«exists_basicOpen_le'» := P2M_GlobalTheory_AmpleSpreadAt_exists_basicOpen_le__0271370c8c4c
