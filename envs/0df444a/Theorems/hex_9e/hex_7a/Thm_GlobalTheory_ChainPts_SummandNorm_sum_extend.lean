-- Prove2me | Theorems.hex_9e.hex_7a.Thm_GlobalTheory_ChainPts_SummandNorm_sum_extend
-- name    : GlobalTheory.ChainPts.SummandNorm.sum_extend
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T23:22:39.806548+00:00
-- url     : https://prove2.me/theorems/9e7ad6b2-0454-57d6-ab83-a999f7e7c6c5
-- title:
--   Summand Norm: sum extend
-- statement:
--   The Summand Norm construction uses the sum extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRelRight.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRelRight.lean#L39-L43

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_88.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UltrametricCoefficientBound
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelRight
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
import Theorems.hex_44.hex_4c.Thm_GlobalTheory_SS_StalkDer_extend
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_3b.hex_3b.Thm_ReciprocityTheory_L2DbarEstimates_F_extend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ChainPts
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.Twist (resM resM_resM app_resM)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SummandNorm
open GlobalTheory.VB (IsFrame)
open GlobalTheory.ChainPts.FrameNorm

theorem GlobalTheory.ChainPts.SummandNorm.sum_extend {C ι κ : Type} [Field C] [Fintype ι] [Fintype κ] (σ : κ → ι) (hσ : Function.Injective σ)
    (cf : κ → C) (g : ι → C) : ∑ j, Function.extend σ cf 0 j * g j = ∑ k, cf k * g (σ k) := by sorry
