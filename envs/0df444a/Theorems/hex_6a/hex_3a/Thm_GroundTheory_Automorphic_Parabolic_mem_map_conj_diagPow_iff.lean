-- Prove2me | Theorems.hex_6a.hex_3a.Thm_GroundTheory_Automorphic_Parabolic_mem_map_conj_diagPow_iff
-- name    : GroundTheory.Automorphic.Parabolic.mem_map_conj_diagPow_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:46:54.041508+00:00
-- url     : https://prove2.me/theorems/6a3af023-704d-51f0-bf15-926092396e60
-- title:
--   Parabolic: mem map conj diag Pow iff
-- statement:
--   The Parabolic construction uses the mem map conj diag Pow iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellChar.lean#L399-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellChar.lean#L399-L419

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

theorem GroundTheory.Automorphic.Parabolic.mem_map_conj_diagPow_iff (ν : Fin n → ℤ) {g : GL (Fin n) F} (hg : g ∈ U) :
    g ∈ (U ⊓ integralGL F n).map (MulAut.conj (diagPow F n ν)).toMonoidHom ↔
      ∀ p : PatIdx T, (GLnLocal.uniformizer F : F) ^ (-(ν p.1.1 - ν p.1.2)) * patCoord T g p ∈ 𝒪[F] := by sorry
