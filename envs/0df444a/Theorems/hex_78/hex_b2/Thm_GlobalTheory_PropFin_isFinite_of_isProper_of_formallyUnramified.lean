-- Prove2me | Theorems.hex_78.hex_b2.Thm_GlobalTheory_PropFin_isFinite_of_isProper_of_formallyUnramified
-- name    : GlobalTheory.PropFin.isFinite_of_isProper_of_formallyUnramified
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:09:37.675055+00:00
-- url     : https://prove2.me/theorems/78b29f7f-0fc1-4248-aca0-734ca7ae32ae
-- title:
--   Prop Fin: is Finite of is Proper of formally Unramified
-- statement:
--   The Prop Fin construction uses the is Finite of is Proper of formally Unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteOfIsProperOfFormallyUnramified.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteOfIsProperOfFormallyUnramified.lean#L15-L25

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_32.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteOfIsProperOfFormallyUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PropFin

theorem GlobalTheory.PropFin.isFinite_of_isProper_of_formallyUnramified :
    ∀ (X S : Scheme.{0}) (f : X ⟶ S) [IsLocallyNoetherian S],
      IsProper f → FormallyUnramified f → IsFinite f := by sorry
