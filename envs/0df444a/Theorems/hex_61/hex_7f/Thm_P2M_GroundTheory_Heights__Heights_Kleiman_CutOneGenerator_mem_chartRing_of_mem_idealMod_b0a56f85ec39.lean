-- Prove2me | Theorems.hex_61.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CutOneGenerator_mem_chartRing_of_mem_idealMod_b0a56f85ec39
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_CutOneGenerator_mem_chartRing_of_mem_idealMod_b0a56f85ec39
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T07:54:44.686604+00:00
-- url     : https://prove2.me/theorems/617fd484-8cea-4290-97fd-664580f6a2bc
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Cut One Generator mem chart Ring of mem ideal Mod b0a56f85ec39: P2 M Ground Theory Heights  Heights Kleiman Cut One Generator mem chart Ring of mem ideal Mo
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Cut One Generator mem chart Ring of mem ideal Mod b0a56f85ec39 construction uses the P2 M Ground Theory Heights  Heights Kleiman Cut One Generator mem chart Ring of mem ideal Mod b0a56f85ec39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCutOneGenerator.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCutOneGenerator.lean#L27-L33

import Mathlib
import Definitions.hex_4c.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CutOneGeneratorSt
import Definitions.hex_e5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GlobalFunctionsIntegralSt
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_7a.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PRestriction
import Definitions.hex_1d.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDimTie
import Definitions.hex_7d.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCutOneGenerator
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
open GroundTheory.Heights₂.Heights.Kleiman.CutOneGenerator
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {K' : Type w} [Field K']
  [Algebra k K'] {N : ℕ} {x : Fin (N + 1) → Ω} {y : Fin (N + 1) → K'}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_CutOneGenerator_mem_chartRing_of_mem_idealMod_b0a56f85ec39 {pp : Ideal (Poly k N)} {I : Chart x} {a : Ω}
    (ha : a ∈ idealMod (x := x) pp I) : a ∈ chartRing k x I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«CutOneGenerator».«mem_chartRing_of_mem_idealMod» := P2M_GroundTheory_Heights__Heights_Kleiman_CutOneGenerator_mem_chartRing_of_mem_idealMod_b0a56f85ec39
