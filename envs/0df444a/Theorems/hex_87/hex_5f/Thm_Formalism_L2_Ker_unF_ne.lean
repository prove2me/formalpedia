-- Prove2me | Theorems.hex_87.hex_5f.Thm_Formalism_L2_Ker_unF_ne
-- name    : Formalism.L2.Ker.unF_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:18:53.650565+00:00
-- url     : https://prove2.me/theorems/875f9d1a-844f-5739-b918-23e64c937220
-- title:
--   Ker: un F ne
-- statement:
--   The Ker construction uses the un F ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/DiagramFitsSourceRank.lean#L118-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/DiagramFitsSourceRank.lean#L118-L123

import Mathlib
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.G
variable {D : D7} (P : Examples₂.EntPl D) (O : ∀ u μ, GL3Theta.LiftObj D (D.chTw u μ)) (B : PlaceMatrixFamily D)
variable {Dx : DivX D} {Tw : TwForms D}

theorem Formalism.L2.Ker.unF_ne (hB : BasOk P O B) (u : D.what₂.Word) (μ : D.what₂.Tup) (hR : GL3Columns.RhoAlg (O u μ)) (w : D.what₂.places.Pl) (i : ℕ) (hi : i < D.R.m)
    (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1)) : unF P O B u μ w i c c' ≠ 0 := by sorry
