-- Prove2me | Theorems.hex_cd.hex_50.Thm_GroundTheory_Automorphic_Parabolic_leviEquivPi_blockRest_self
-- name    : GroundTheory.Automorphic.Parabolic.leviEquivPi_blockRest_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:15:32.4878+00:00
-- url     : https://prove2.me/theorems/cd50856b-affd-5571-911e-fa2fb199873f
-- title:
--   Parabolic: levi Equiv Pi block Rest self
-- statement:
--   The Parabolic construction uses the levi Equiv Pi block Rest self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLeviBlock.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLeviBlock.lean#L88-L90

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_2f.hex_e1.Def_GroundTheory_AutomorphicForms_CuspidalSplitting
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {δ : Fin n → ℕ}

theorem GroundTheory.Automorphic.Parabolic.leviEquivPi_blockRest_self (a : Set.range δ) (x : levi F n δ) :
    leviEquivPi F δ (blockRest F δ a x) a = 1 := by sorry
