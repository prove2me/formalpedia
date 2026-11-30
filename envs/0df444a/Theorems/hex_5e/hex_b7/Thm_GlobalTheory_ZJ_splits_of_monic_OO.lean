-- Prove2me | Theorems.hex_5e.hex_b7.Thm_GlobalTheory_ZJ_splits_of_monic_OO
-- name    : GlobalTheory.ZJ.splits_of_monic_OO
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:48:32.530205+00:00
-- url     : https://prove2.me/theorems/5eb7063b-e85e-56cd-86c6-d8de5e7c25a7
-- title:
--   ZJ: splits of monic OO
-- statement:
--   The ZJ construction uses the splits of monic OO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/KbIsAlgClosedAndConj.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/KbIsAlgClosedAndConj.lean#L17-L24

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ
open IsLocalRing Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.ZJ.splits_of_monic_OO {q : (OO p)[X]} (hq : q.Monic) : q.Splits := by sorry
