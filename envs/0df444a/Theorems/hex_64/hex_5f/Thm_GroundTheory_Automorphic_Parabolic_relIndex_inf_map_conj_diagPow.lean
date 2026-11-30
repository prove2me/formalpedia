-- Prove2me | Theorems.hex_64.hex_5f.Thm_GroundTheory_Automorphic_Parabolic_relIndex_inf_map_conj_diagPow
-- name    : GroundTheory.Automorphic.Parabolic.relIndex_inf_map_conj_diagPow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:44:22.038695+00:00
-- url     : https://prove2.me/theorems/645f9c4d-052d-504f-b95d-27f9f3081741
-- title:
--   Parabolic: rel Index inf map conj diag Pow
-- statement:
--   The Parabolic construction uses the rel Index inf map conj diag Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellChar.lean#L506-L553
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellChar.lean#L506-L553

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
  (hT : ∀ i j, T i j → γ i < γ j) (hTt : ∀ i j k, T i j → T j k → T i k)
  {U : Subgroup (GL (Fin n) F)} (hU : IsPatternGroup (F := F) (T := T) U)
  (hUc : IsClosed (U : Set (GL (Fin n) F)))
include hT hTt hU hUc

theorem GroundTheory.Automorphic.Parabolic.relIndex_inf_map_conj_diagPow (ν : Fin n → ℤ) :
    (((U ⊓ integralGL F n).map (MulAut.conj (diagPow F n ν)).toMonoidHom).relIndex
      (U ⊓ integralGL F n) : ℝ) =
      ∏ p : PatIdx T, ((Measures.modulus (GLnLocal.uniformizer F : F) : ℝ)⁻¹) ^
        (ν p.1.1 - ν p.1.2).toNat := by sorry
