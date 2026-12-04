-- Prove2me | Theorems.hex_8a.hex_d6.Thm_GroundTheory_Automorphic_BanachRep_exists_isOpen_forall_eq_of_finiteDimensional
-- name    : GroundTheory.Automorphic.BanachRep.exists_isOpen_forall_eq_of_finiteDimensional
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:28:12.703489+00:00
-- url     : https://prove2.me/theorems/8ad6a12c-3dba-5d81-a089-13c95b66d5f8
-- title:
--   Banach Rep: exists is Open forall eq of finite Dimensional
-- statement:
--   The Banach Rep construction uses the exists is Open forall eq of finite Dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/FixedOpen.lean#L27-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/FixedOpen.lean#L27-L99

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Definitions.hex_19.hex_e9.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_FixedOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function Module
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.BanachRep
variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L]
  [TotallyDisconnectedSpace L] [T2Space L]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem GroundTheory.Automorphic.BanachRep.exists_isOpen_forall_eq_of_finiteDimensional (σ : BanachRep L E) (v : E)
    (hv : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g : L => σ g v))) :
    ∃ U : Subgroup L, IsOpen (U : Set L) ∧ ∀ u ∈ U, σ u v = v := by sorry
