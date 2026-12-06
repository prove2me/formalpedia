-- Prove2me | Theorems.hex_65.hex_72.Thm_GlobalTheory_BCT_GlobLev_map_one_entry
-- name    : GlobalTheory.BCT.GlobLev.map_one_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:24:42.947661+00:00
-- url     : https://prove2.me/theorems/6572c4ca-6340-5ef2-9f3a-5b9ea408a562
-- title:
--   Glob Lev: map one entry
-- statement:
--   The Glob Lev construction uses the map one entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyLocalIntegralPointsMemOpenSubgroupDefi.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyLocalIntegralPointsMemOpenSubgroupDefi.lean#L17-L20

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
import Definitions.hex_a8.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyLocalCompactSmall
import Definitions.hex_b8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyLocalIntegralPointsMemOpenSubgroupDefi
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.BCT.GlobLev GlobalTheory.SplitPts GroundTheory.Automorphic Topology
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.GlobLev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.BCT.GlobLev.map_one_entry {R : Type} [Ring R] (f : Ad E →+* R) (i j : Fin n) :
    f ((1 : Matrix (Fin n) (Fin n) (Ad E)) i j) = (1 : Matrix (Fin n) (Fin n) R) i j := by sorry
