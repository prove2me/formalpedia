-- Prove2me | Theorems.hex_d1.hex_69.Thm_GroundTheory_Automorphic_Parabolic_nontrivial_leviJacquetModule_self
-- name    : GroundTheory.Automorphic.Parabolic.nontrivial_leviJacquetModule_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:15:11.415131+00:00
-- url     : https://prove2.me/theorems/d1692a16-e914-5fd3-a50b-95b299e04271
-- title:
--   Parabolic: nontrivial levi Jacquet Module self
-- statement:
--   The Parabolic construction uses the nontrivial levi Jacquet Module self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLeviJacquet.lean#L250-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLeviJacquet.lean#L250-L261

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_77.hex_de.Def_GroundTheory_AutomorphicForms_LeviStagesExact
import Definitions.hex_74.hex_6b.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviJacquet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology MeasureTheory Measure
universe u
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β : Fin n → ℕ}
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GroundTheory.Automorphic.Parabolic.nontrivial_leviJacquetModule_self {U : Type*} [AddCommGroup U] [Module ℂ U]
    [Nontrivial U] (ρ : Representation ℂ (levi F n β) U) :
    Nontrivial (LeviJacquetModule β β ρ) := by sorry
