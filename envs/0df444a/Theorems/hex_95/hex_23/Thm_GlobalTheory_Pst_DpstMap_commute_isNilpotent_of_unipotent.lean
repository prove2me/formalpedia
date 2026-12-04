-- Prove2me | Theorems.hex_95.hex_23.Thm_GlobalTheory_Pst_DpstMap_commute_isNilpotent_of_unipotent
-- name    : GlobalTheory.Pst.DpstMap.commute_isNilpotent_of_unipotent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:32:58.153325+00:00
-- url     : https://prove2.me/theorems/95235ff5-bd83-5a7b-8896-2aeb44b7adec
-- title:
--   Dpst Map: commute is Nilpotent of unipotent
-- statement:
--   The Dpst Map construction uses the commute is Nilpotent of unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CommuteIsNilpotentOfUnipotent.lean#L195-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CommuteIsNilpotentOfUnipotent.lean#L195-L206

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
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

theorem GlobalTheory.Pst.DpstMap.commute_isNilpotent_of_unipotent {R : Type} [Ring R] {a b : R} (u : Rˣ) (hu : IsNilpotent ((u : R) - 1))
    (n : ℤ) (hc : Commute (u : R) b) (hb : b = a * ((u ^ n : Rˣ) : R)) : Commute a b ∧ IsNilpotent (b - a) := by sorry
