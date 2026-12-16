-- Prove2me | Theorems.hex_a5.hex_d2.Thm_GlobalTheory_TorsCount_map_zero_of_add
-- name    : GlobalTheory.TorsCount.map_zero_of_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:57:43.923907+00:00
-- url     : https://prove2.me/theorems/a5d239dc-a63c-55ef-9bb2-2c4bc2d34615
-- title:
--   Tors Count: map zero of add
-- statement:
--   The Tors Count construction uses the map zero of add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFamilySurjectiveIffGeometricPoint.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFamilySurjectiveIffGeometricPoint.lean#L15-L19

import Mathlib
import Definitions.hex_d1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaAwayPowSelf
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_77.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetOfGeom
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapComp
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenLocusTorsionSectionsHeckeKernel
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFamilySurjectiveIffGeometricPoint
import Theorems.hex_ca.hex_0d.Thm_GlobalTheory_Moduli_LevelAction_map_zero_of_add
import Theorems.hex_5e.hex_0a.Thm_GlobalTheory_UnderMap_map_zero_of_add
import Theorems.hex_56.hex_ff.Thm_GlobalTheory_UnifPoint_map_zero_of_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.HTSympCover
open GlobalTheory GlobalTheory.TorsCount
variable {κ Q : Type} [Fintype κ] [Group Q]

theorem GlobalTheory.TorsCount.map_zero_of_add {L : Type} [AddCommGroup L] (e : L → Q) (hadd : ∀ a c, e (a + c) = e a * e c) :
    e 0 = 1 := by sorry
