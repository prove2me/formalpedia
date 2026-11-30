-- Prove2me | Theorems.hex_55.hex_04.Thm_P2M_GlobalTheory_ClosedGlue_app_comp___eq_zero_iff_f70cda3006ee
-- name    : P2M_GlobalTheory_ClosedGlue_app_comp___eq_zero_iff_f70cda3006ee
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:59:09.248532+00:00
-- url     : https://prove2.me/theorems/550437f3-d08c-5385-871a-d5159800a1f0
-- title:
--   P2 M Global Theory Closed Glue app comp   eq zero iff f70cda3006ee: P2 M Global Theory Closed Glue app comp   eq zero iff f70cda3006ee
-- statement:
--   The P2 M Global Theory Closed Glue app comp   eq zero iff f70cda3006ee construction uses the P2 M Global Theory Closed Glue app comp   eq zero iff f70cda3006ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedSubschemeGlueLocalCondition.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedSubschemeGlueLocalCondition.lean#L15-L23

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_65.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowKillsOnCompactOfLocalStatement
import Definitions.hex_80.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulAppEqZeroNearOfRepresentedStatement
import Definitions.hex_7e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeGlueLocalCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ClosedGlue
open Scheme TopologicalSpace

theorem P2M_GlobalTheory_ClosedGlue_app_comp___eq_zero_iff_f70cda3006ee {T S : Scheme.{0}} (U : S.Opens) (g : T ⟶ U) (V : U.toScheme.Opens)
    (x : Γ(S, U.ι ''ᵁ V)) :
    ((g ≫ U.ι).app (U.ι ''ᵁ V)).hom x = 0 ↔ (g.app V).hom x = 0 := by sorry

alias «GlobalTheory».«ClosedGlue».«app_comp_ι_eq_zero_iff» := P2M_GlobalTheory_ClosedGlue_app_comp___eq_zero_iff_f70cda3006ee
