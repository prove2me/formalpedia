-- Prove2me | Theorems.hex_bb.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_le_sup_prod_smul_4b3106029804
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_le_sup_prod_smul_4b3106029804
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:58:52.501156+00:00
-- url     : https://prove2.me/theorems/bb1136d3-0a86-4069-b270-ecc0a991321e
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman le sup prod smul 4b3106029804: P2 M Ground Theory Heights  Heights Kleiman le sup prod smul 4b3106029804
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman le sup prod smul 4b3106029804 construction uses the P2 M Ground Theory Heights  Heights Kleiman le sup prod smul 4b3106029804 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepThree.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepThree.lean#L91-L99

import Mathlib
import Definitions.hex_70.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsStepThreeAway
import Definitions.hex_fe.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsStepThreeOnW
import Definitions.hex_4c.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepThree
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
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_le_sup_prod_smul_4b3106029804 {ι : Type*} {G F : Submodule A M} (s : Finset ι) (P : ι → Ideal A)
    (h : ∀ i ∈ s, F ≤ G ⊔ P i • F) : F ≤ G ⊔ (∏ i ∈ s, P i) • F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«le_sup_prod_smul» := P2M_GroundTheory_Heights__Heights_Kleiman_le_sup_prod_smul_4b3106029804
