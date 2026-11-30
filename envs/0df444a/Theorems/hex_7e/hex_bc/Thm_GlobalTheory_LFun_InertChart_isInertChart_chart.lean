-- Prove2me | Theorems.hex_7e.hex_bc.Thm_GlobalTheory_LFun_InertChart_isInertChart_chart
-- name    : GlobalTheory.LFun.InertChart.isInertChart_chart
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:07:19.388237+00:00
-- url     : https://prove2.me/theorems/7ebc3ce5-4372-59b6-8df0-a317c1874ef0
-- title:
--   Inert Chart: is Inert Chart chart
-- statement:
--   The Inert Chart construction uses the is Inert Chart chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUniqueIsConjAt.lean#L477-L489
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUniqueIsConjAt.lean#L477-L489

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_4b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMemIntegralUnitaryDoubleCosetOfGLnDoubleC
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
open GlobalTheory.LFun.InertChart
variable {σ : E →ₐ[F] E}
variable {h : w.under (𝓞 F) = v} {c : w.adicCompletion E →+* w.adicCompletion E}
variable {n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)}

theorem GlobalTheory.LFun.InertChart.isInertChart_chart (hw : IsInertAt F E v w) (hc : IsConjAt σ h c) {a : GL (Fin n) (w.adicCompletion E)}
    (ha' : IsFrameAt w L a) (ha : cT c a.1 * J.map (algebraMap E _) * a.1 = antiJ _ n) :
    IsInertChart σ J L h c (chart hw hc ha) := by sorry
