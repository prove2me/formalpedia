-- Prove2me | Theorems.hex_7e.hex_04.Thm_Formalism_L2_Ker_kfTieC_un
-- name    : Formalism.L2.Ker.kfTieC_un
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:22:09.292161+00:00
-- url     : https://prove2.me/theorems/7e04cc63-92f0-5d2e-8c80-ca661715fc35
-- title:
--   Ker: kf Tie C un
-- statement:
--   The Ker construction uses the kf Tie C un property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/DiagramFitsSourceRank.lean#L125-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/DiagramFitsSourceRank.lean#L125-L133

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

theorem Formalism.L2.Ker.kfTieC_un (hB : BasOk P O B) (hS : CanS P B) (hT : CanT P B) (hL : TwLe D) (h : KerEntHyp P O B Dx Tw) (u : D.what₂.Word) (μ : D.what₂.Tup)
    (hR : GL3Columns.RhoAlg (O u μ)) (w : D.what₂.places.Pl) : (kfTieC P O B hB hS hT hL h u μ w).UnIs := by sorry
