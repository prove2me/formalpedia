-- Prove2me | Theorems.hex_93.hex_5a.Thm_GlobalTheory_AmpleGen_isRelAcyclic_of_not_NV
-- name    : GlobalTheory.AmpleGen.isRelAcyclic_of_not_NV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:27:48.3354+00:00
-- url     : https://prove2.me/theorems/935ac4d5-d933-5e9f-bb7d-fa05f105e308
-- title:
--   Ample Gen: is Rel Acyclic of not NV
-- statement:
--   The Ample Gen construction uses the is Rel Acyclic of not NV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativelyAcyclicOfCechVanishingAllCovers.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativelyAcyclicOfCechVanishingAllCovers.lean#L13-L32

import Mathlib
import Definitions.hex_8b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Tri
import Definitions.hex_66.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyAcyclicOfCechVanishingAllCovers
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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleGen
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AmpleGen

theorem GlobalTheory.AmpleGen.isRelAcyclic_of_not_NV : ∀ (K : Type) [Field K] (A : Over (Sp K)) [GrpObj A] (P : LB A.left),
    (∀ j : ℕ, ¬ NV A P (j + 1)) → GlobalTheory.CxForm.IsRelAcyclic A.hom A.hom P := by sorry
