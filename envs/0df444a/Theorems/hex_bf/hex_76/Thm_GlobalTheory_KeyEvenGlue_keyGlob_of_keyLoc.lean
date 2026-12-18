-- Prove2me | Theorems.hex_bf.hex_76.Thm_GlobalTheory_KeyEvenGlue_keyGlob_of_keyLoc
-- name    : GlobalTheory.KeyEvenGlue.keyGlob_of_keyLoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:45:40.237819+00:00
-- url     : https://prove2.me/theorems/bf76c788-bdee-5e73-829f-958834b9dcdd
-- title:
--   Key Even Glue: key Glob of key Loc
-- statement:
--   The Key Even Glue construction uses the key Glob of key Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyFormulaEvenDegenerationGlobalOfLocalUnits.lean#L33-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyFormulaEvenDegenerationGlobalOfLocalUnits.lean#L33-L49

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_ab.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfCompatibleRationalLocalUnitsStatement
import Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyValuesDetOmegaDeltaLocalUnitsStatement
import Definitions.hex_4e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyFormulaEvenDegenerationGlobalOfLocalUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.KeyEvenGlue

theorem GlobalTheory.KeyEvenGlue.keyGlob_of_keyLoc : ∀ κ : Rule, Homog (fun _ => 1) κ → Funct κ → KeyLoc κ → KeyGlob := by sorry
