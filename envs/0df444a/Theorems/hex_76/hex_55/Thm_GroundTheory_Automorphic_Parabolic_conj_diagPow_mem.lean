-- Prove2me | Theorems.hex_76.hex_55.Thm_GroundTheory_Automorphic_Parabolic_conj_diagPow_mem
-- name    : GroundTheory.Automorphic.Parabolic.conj_diagPow_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:52:57.610838+00:00
-- url     : https://prove2.me/theorems/765596c6-00f5-5036-919a-3135feabc963
-- title:
--   Parabolic: conj diag Pow mem
-- statement:
--   The Parabolic construction uses the conj diag Pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellChar.lean#L384-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellChar.lean#L384-L392

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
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
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {γ : Fin n → ℕ} {T : Fin n → Fin n → Prop} [DecidableRel T]
  (hT : ∀ i j, T i j → γ i < γ j)
  {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)
include hT hU

theorem GroundTheory.Automorphic.Parabolic.conj_diagPow_mem (ν : Fin n → ℤ) {g : GL (Fin n) F} (hg : g ∈ U) :
    (diagPow F n ν)⁻¹ * g * diagPow F n ν ∈ U := by sorry
