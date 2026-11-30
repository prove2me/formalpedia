-- Prove2me | Theorems.hex_c8.hex_af.Thm_GroundTheory_Automorphic_Parabolic_cellInducing_apply
-- name    : GroundTheory.Automorphic.Parabolic.cellInducing_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:55:53.771772+00:00
-- url     : https://prove2.me/theorems/c8af8864-626e-5633-8da3-f6c881ddf1b0
-- title:
--   Parabolic: cell Inducing apply
-- statement:
--   The Parabolic construction uses the cell Inducing apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaJacquetCell.lean#L444-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaJacquetCell.lean#L444-L447

import Mathlib
import Definitions.hex_c4.hex_92.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellGroups
import Definitions.hex_7d.hex_23.Def_GroundTheory_AutomorphicForms_GeometricLemmaCount
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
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
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset Filter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (levi F n β) W)

theorem GroundTheory.Automorphic.Parabolic.cellInducing_apply (b : cellLeviSub F β γ w) (x : Representation.Coinvariants (cellRepA β γ w σ)) :
    cellInducing β γ w σ b x =
      ((cellChar F β γ w ((b : levi F n γ) : GL (Fin n) F) : ℝ) : ℂ) •
        cellCoinvRep σ (cellLeviSubIncl F β γ w b) x := by sorry
