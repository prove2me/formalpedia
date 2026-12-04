-- Prove2me | Theorems.hex_53.hex_ad.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_heq_cast
-- name    : GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan.heq_cast
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:40:06.500772+00:00
-- url     : https://prove2.me/theorems/53ad4aa7-6a93-52c8-9cbe-1c5ea322c69c
-- title:
--   Lat Span: heq cast
-- statement:
--   The Lat Span construction uses the heq cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeFamilyAdoptionSecond.lean#L687-L689
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeFamilyAdoptionSecond.lean#L687-L689

import Mathlib
import Definitions.hex_66.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTB
import Definitions.hex_c9.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealPins
import Definitions.hex_b9.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealRec
import Definitions.hex_d3.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NMjT
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_ab.hex_d9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SemilinearExtensionBases
import Definitions.hex_fe.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FractionalBaseInclusion
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisTensor
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FractionFieldEmbeddingCompat
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_6a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsFurther
import Definitions.hex_f1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeFamilyAdoptionSecond
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroupAverageFixedPoints
noncomputable section
open scoped TensorProduct
open Module NumberField
noncomputable section
open scoped TensorProduct
open Module NumberField
noncomputable section
open scoped TensorProduct
open Module NumberField
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.FWT Formalism.IndefR.NX Formalism.L2.Pj
open Formalism.L2.Rows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GroupAverageFixedPoints.GlobalTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan
attribute [local instance] algKK

theorem GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan.heq_cast {R : Type} {n m : ℕ} (h : n = m) (z : Fin m → R) : HEq z (z ∘ Fin.cast h) := by sorry
