-- Prove2me | Theorems.hex_cc.hex_53.Thm_GroundTheory_Automorphic_Parabolic_exact_leviJacquetMap
-- name    : GroundTheory.Automorphic.Parabolic.exact_leviJacquetMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:44:19.631393+00:00
-- url     : https://prove2.me/theorems/cc53099b-6cdf-5ba5-8f58-62997889eadb
-- title:
--   Parabolic: exact levi Jacquet Map
-- statement:
--   The Parabolic construction uses the exact levi Jacquet Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesExact.lean#L87-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesExact.lean#L87-L93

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
variable {U U' U'' : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
  [AddCommGroup U''] [Module ℂ U''] {σ : Representation ℂ (levi F n β) U}
  {σ' : Representation ℂ (levi F n β) U'} {σ'' : Representation ℂ (levi F n β) U''}

theorem GroundTheory.Automorphic.Parabolic.exact_leviJacquetMap (h : Refines β γ) (hσ' : IsSmooth σ') (hσ'' : IsSmooth σ'')
    (f : Representation.IntertwiningMap σ σ') (g : Representation.IntertwiningMap σ' σ'')
    (hfg : Function.Exact f g) :
    Function.Exact (leviJacquetMap h f) (leviJacquetMap h g) := by sorry
