-- Prove2me | Theorems.hex_7b.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_le_saturation_d6d558dedd9a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_le_saturation_d6d558dedd9a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:05:58.048567+00:00
-- url     : https://prove2.me/theorems/7bd90a17-283f-5685-a07e-32db29742ae0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel le saturation d6d558dedd9a: P2 M Ground Theory Heights  Heights Hilbert Samuel le saturation d6d558dedd9a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel le saturation d6d558dedd9a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel le saturation d6d558dedd9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SaturatedSaturation.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SaturatedSaturation.lean#L38-L40

import Mathlib
import Definitions.hex_fe.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLattice
import Definitions.hex_9f.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_Assembly
import Definitions.hex_77.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PRelSlopeQuot
import Definitions.hex_cc.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SaturatedSaturation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open NumberField TensorProduct ComplexAt
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LatticeLemmas
noncomputable section
variable {K : Type} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_le_saturation_d6d558dedd9a {M : Type*} [AddCommGroup M] [Module (𝓞 K) M] (F : Submodule (𝓞 K) M) :
    F ≤ saturation F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«le_saturation» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_le_saturation_d6d558dedd9a
