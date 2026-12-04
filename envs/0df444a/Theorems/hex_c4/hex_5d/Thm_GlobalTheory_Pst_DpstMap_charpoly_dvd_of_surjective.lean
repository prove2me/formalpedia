-- Prove2me | Theorems.hex_c4.hex_5d.Thm_GlobalTheory_Pst_DpstMap_charpoly_dvd_of_surjective
-- name    : GlobalTheory.Pst.DpstMap.charpoly_dvd_of_surjective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:13:43.254569+00:00
-- url     : https://prove2.me/theorems/c45d371e-dcb1-5241-b310-06bed795b5b2
-- title:
--   Dpst Map: charpoly dvd of surjective
-- statement:
--   The Dpst Map construction uses the charpoly dvd of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CommuteIsNilpotentOfUnipotent.lean#L157-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CommuteIsNilpotentOfUnipotent.lean#L157-L174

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

theorem GlobalTheory.Pst.DpstMap.charpoly_dvd_of_surjective {K M M' : Type} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup M'] [Module K M'] [FiniteDimensional K M'] (F : M →ₗ[K] M') (hF : Function.Surjective F)
    (T : Module.End K M) (T' : Module.End K M') (hT : ∀ x, F (T x) = T' (F x)) :
    T'.charpoly ∣ T.charpoly := by sorry
