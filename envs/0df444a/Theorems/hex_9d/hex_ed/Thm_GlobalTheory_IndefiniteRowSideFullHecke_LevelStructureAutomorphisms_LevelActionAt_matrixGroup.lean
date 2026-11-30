-- Prove2me | Theorems.hex_9d.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelStructureAutomorphisms_LevelActionAt_matrixGroup
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms.LevelActionAt.matrixGroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:40:31.651327+00:00
-- url     : https://prove2.me/theorems/9ded0649-5764-5177-be38-cf77ff6adc80
-- title:
--   Level Action At: matrix Group
-- statement:
--   The Level Action At construction uses the matrix Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/LevelCarrying.lean#L144-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/LevelCarrying.lean#L144-L149

import Mathlib
import Definitions.hex_71.hex_89.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsCombAt
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_87.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LevelCarrying
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions Formalism.BasicNotions
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms.LevelActionAt.matrixGroup {T : Core D} {j : ℕ} (h : LevelActionAt T j)
    (f : G0g D.nd →* LevelAut (T.Q.Dw j) T.Q.l) :
    ActionLaws (fun g => levelRel (T.Q.Xo j) T.Q.c (f g) : RelFam (T.Q.Xo j) T.Q.c (G0g D.nd)) ∧
      ∀ c' : Coeff T.Q.l, T.Q.c.F ≤ c'.F →
        ActionLaws (fun g => levelRel (T.Q.Xo j) c' (f g) : RelFam (T.Q.Xo j) c' (G0g D.nd)) := by sorry
