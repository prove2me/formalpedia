-- Prove2me | Theorems.hex_ae.hex_a2.Thm_GroundTheory_Automorphic_Parabolic_cellChar_eq_one_of_mem_integralGL
-- name    : GroundTheory.Automorphic.Parabolic.cellChar_eq_one_of_mem_integralGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:44:18.747134+00:00
-- url     : https://prove2.me/theorems/aea2deb8-26f9-52fb-8cd5-8ab05d823c14
-- title:
--   Parabolic: cell Char eq one of mem integral GL
-- statement:
--   The Parabolic construction uses the cell Char eq one of mem integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellChar.lean#L668-L681
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellChar.lean#L668-L681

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
variable {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
variable (β γ w)

theorem GroundTheory.Automorphic.Parabolic.cellChar_eq_one_of_mem_integralGL {k : GL (Fin n) F}
    (hk : k ∈ cellLeviParabolic F β γ w) (hk' : k ∈ integralGL F n) :
    cellChar F β γ w k = 1 := by sorry
