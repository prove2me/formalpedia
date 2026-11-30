-- Prove2me | Theorems.hex_6a.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_finrank_quotH_irrelevant_f2a17780387b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_finrank_quotH_irrelevant_f2a17780387b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:29:24.81036+00:00
-- url     : https://prove2.me/theorems/6a2fcf84-2ac0-52c5-b252-6c302354c469
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt finrank quot H irrelevant f2a17780387b: P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt finrank quot H irrelevan
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt finrank quot H irrelevant f2a17780387b construction uses the P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt finrank quot H irrelevant f2a17780387b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFilt.lean#L121-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFilt.lean#L121-L146

import Mathlib
import Definitions.hex_82.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltSt
import Definitions.hex_7e.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltKernelSt
import Definitions.hex_dc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltStepSt
import Definitions.hex_63.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltFiniteSt
import Definitions.hex_a5.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationExists
import Definitions.hex_32.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSubvarDrop
import Definitions.hex_ff.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_QuotGraded
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_67.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFilt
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
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.SectionCount GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_finrank_quotH_irrelevant_f2a17780387b (F : SubSystem k x Ω) (pp : Ideal (Poly k N))
    (hpp : ∀ i, (X i : Poly k N) ∈ pp) :
    Module.finrank k (SubSystem.quotH F (F.twist (idealSys x pp)) 0) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionCount».«Drop».«Filt».«finrank_quotH_irrelevant» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_finrank_quotH_irrelevant_f2a17780387b
