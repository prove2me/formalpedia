-- Prove2me | Theorems.hex_7b.hex_f0.Thm_GlobalTheory_Pst_DpstMap_isNilpotent_zpow_sub_one
-- name    : GlobalTheory.Pst.DpstMap.isNilpotent_zpow_sub_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:33:54.308527+00:00
-- url     : https://prove2.me/theorems/7bf02299-3023-5915-9711-d3f8f6884ead
-- title:
--   Dpst Map: is Nilpotent zpow sub one
-- statement:
--   The Dpst Map construction uses the is Nilpotent zpow sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CommuteIsNilpotentOfUnipotent.lean#L176-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CommuteIsNilpotentOfUnipotent.lean#L176-L193

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Theorems.hex_a3.hex_50.Thm_GlobalTheory_WeilDeligne_FrobSemisimpleUnique_isNilpotent_zpow_sub_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.DpstMap

theorem GlobalTheory.Pst.DpstMap.isNilpotent_zpow_sub_one {R : Type} [Ring R] (u : Rˣ) (hu : IsNilpotent ((u : R) - 1)) (n : ℤ) :
    IsNilpotent (((u ^ n : Rˣ) : R) - 1) := by sorry
