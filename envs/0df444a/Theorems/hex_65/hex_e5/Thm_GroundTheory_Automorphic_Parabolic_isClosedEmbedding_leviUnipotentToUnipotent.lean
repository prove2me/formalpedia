-- Prove2me | Theorems.hex_65.hex_e5.Thm_GroundTheory_Automorphic_Parabolic_isClosedEmbedding_leviUnipotentToUnipotent
-- name    : GroundTheory.Automorphic.Parabolic.isClosedEmbedding_leviUnipotentToUnipotent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:51:08.569527+00:00
-- url     : https://prove2.me/theorems/65e5c720-0a1a-4978-a8c8-6a58e10453f7
-- title:
--   Parabolic: is Closed Embedding levi Unipotent To Unipotent
-- statement:
--   The Parabolic construction uses the is Closed Embedding levi Unipotent To Unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesExact.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesExact.lean#L38-L43

import Mathlib
import Definitions.hex_93.hex_05.Def_GroundTheory_AutomorphicForms_LeviStagesJacquet
import Definitions.hex_77.hex_de.Def_GroundTheory_AutomorphicForms_LeviStagesExact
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
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ}

theorem GroundTheory.Automorphic.Parabolic.isClosedEmbedding_leviUnipotentToUnipotent :
    IsClosedEmbedding (leviUnipotentToUnipotent F n β γ) := by sorry
