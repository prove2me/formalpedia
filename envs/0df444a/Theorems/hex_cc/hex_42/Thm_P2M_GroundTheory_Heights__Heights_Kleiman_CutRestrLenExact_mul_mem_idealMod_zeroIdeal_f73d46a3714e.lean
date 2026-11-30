-- Prove2me | Theorems.hex_cc.hex_42.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CutRestrLenExact_mul_mem_idealMod_zeroIdeal_f73d46a3714e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_CutRestrLenExact_mul_mem_idealMod_zeroIdeal_f73d46a3714e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:29:57.689226+00:00
-- url     : https://prove2.me/theorems/cc4281aa-5593-442a-80ba-7ec5295463f7
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Cut Restr Len Exact mul mem ideal Mod zero Ideal f73d46a3714e: P2 M Ground Theory Heights  Heights Kleiman Cut Restr Len Exact mul mem ideal Mod zero Ideal
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Cut Restr Len Exact mul mem ideal Mod zero Ideal f73d46a3714e construction uses the P2 M Ground Theory Heights  Heights Kleiman Cut Restr Len Exact mul mem ideal Mod zero Ideal f73d46a3714e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCutRestrLenExact.lean#L25-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCutRestrLenExact.lean#L25-L79

import Mathlib
import Definitions.hex_e1.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StCutRestrLenExact
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_34.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionMulInj
import Definitions.hex_8e.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepThreeAway
import Definitions.hex_d1.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSurjectiveClosed
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
import Definitions.hex_6f.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PZeroIdealChart
import Definitions.hex_83.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCutRestrLenExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CutRestrLenExact
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_CutRestrLenExact_mul_mem_idealMod_zeroIdeal_f73d46a3714e (L : LineBundle S x) {σ : Ω} (I : Chart x) (hσ : σ ∈ L.sub I) (y : Ω)
    (hy : ∀ δ ∈ L.sub I, y * δ ∈ chartRing S x I) :
    σ * y ∈ idealMod (zeroIdeal L.toSubSystem σ) I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«CutRestrLenExact».«mul_mem_idealMod_zeroIdeal» := P2M_GroundTheory_Heights__Heights_Kleiman_CutRestrLenExact_mul_mem_idealMod_zeroIdeal_f73d46a3714e
