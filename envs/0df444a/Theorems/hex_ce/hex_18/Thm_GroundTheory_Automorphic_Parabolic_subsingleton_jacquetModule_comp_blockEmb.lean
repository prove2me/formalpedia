-- Prove2me | Theorems.hex_ce.hex_18.Thm_GroundTheory_Automorphic_Parabolic_subsingleton_jacquetModule_comp_blockEmb
-- name    : GroundTheory.Automorphic.Parabolic.subsingleton_jacquetModule_comp_blockEmb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:24:03.897132+00:00
-- url     : https://prove2.me/theorems/ce18fbfd-b717-5686-8fd6-3d254c686301
-- title:
--   Parabolic: subsingleton jacquet Module comp block Emb
-- statement:
--   The Parabolic construction uses the subsingleton jacquet Module comp block Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L201-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L201-L225

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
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

theorem GroundTheory.Automorphic.Parabolic.subsingleton_jacquetModule_comp_blockEmb {U : Type*} [AddCommGroup U] [Module ℂ U]
    {τ : Representation ℂ (levi F n δ) U} (hτc : IsCuspidal τ) {a : Set.range δ}
    {ε : Fin (blockSize δ a) → ℕ} (hε : ∃ k l, ε k ≠ ε l) :
    Subsingleton (JacquetModule F (blockSize δ a) ε (τ.comp (blockEmb F δ a))) := by sorry
