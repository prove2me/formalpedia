-- Prove2me | Theorems.hex_5c.hex_9c.Thm_GroundTheory_Automorphic_Parabolic_prod_patIdx
-- name    : GroundTheory.Automorphic.Parabolic.prod_patIdx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:44:21.410721+00:00
-- url     : https://prove2.me/theorems/5c9c42c4-60d3-5e9a-9b21-8addc502c6d1
-- title:
--   Parabolic: prod pat Idx
-- statement:
--   The Parabolic construction uses the prod pat Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellChar.lean#L683-L686
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaCellChar.lean#L683-L686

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

theorem GroundTheory.Automorphic.Parabolic.prod_patIdx {P : Fin n → Fin n → Prop} [DecidableRel P] (f : Fin n × Fin n → ℝ) :
    ∏ p : PatIdx P, f p.1 = ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => P p.1 p.2), f p := by sorry
