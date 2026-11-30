-- Prove2me | Theorems.hex_67.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CutRestrLenExact_idealMod_sup_mul_le_8597a18b0759
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_CutRestrLenExact_idealMod_sup_mul_le_8597a18b0759
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:29:15.612868+00:00
-- url     : https://prove2.me/theorems/676e1cce-4efe-517d-bbb3-c7839c376e4a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Cut Restr Len Exact ideal Mod sup mul le 8597a18b0759: P2 M Ground Theory Heights  Heights Kleiman Cut Restr Len Exact ideal Mod sup mul le 8597a18b0759
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Cut Restr Len Exact ideal Mod sup mul le 8597a18b0759 construction uses the P2 M Ground Theory Heights  Heights Kleiman Cut Restr Len Exact ideal Mod sup mul le 8597a18b0759 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCutRestrLenExact.lean#L101-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCutRestrLenExact.lean#L101-L132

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_CutRestrLenExact_idealMod_sup_mul_le_8597a18b0759 (L : LineBundle S x) (σ : Ω) {pp : Ideal (Poly S N)}
    (hpp : ∀ f ∈ pp, ∀ d : ℕ, homogeneousComponent d f ∈ pp) (I : Chart x) :
    idealMod (pp ⊔ zeroIdeal L.toSubSystem σ) I * L.sub I ≤
      idealMod pp I * L.sub I ⊔ Submodule.span (chartRing S x I) {σ} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«CutRestrLenExact».«idealMod_sup_mul_le» := P2M_GroundTheory_Heights__Heights_Kleiman_CutRestrLenExact_idealMod_sup_mul_le_8597a18b0759
