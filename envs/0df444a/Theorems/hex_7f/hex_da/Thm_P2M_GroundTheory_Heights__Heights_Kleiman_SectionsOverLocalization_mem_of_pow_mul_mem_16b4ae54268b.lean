-- Prove2me | Theorems.hex_7f.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_pow_mul_mem_16b4ae54268b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_pow_mul_mem_16b4ae54268b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:37:00.291664+00:00
-- url     : https://prove2.me/theorems/7fda5640-6ba5-5770-8124-d651d21a25f1
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem of pow mul mem 16b4ae54268b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem of pow mul mem 16b4ae
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem of pow mul mem 16b4ae54268b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem of pow mul mem 16b4ae54268b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAmpleByFiniteMapOfFinite.lean#L18-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAmpleByFiniteMapOfFinite.lean#L18-L39

import Mathlib
import Definitions.hex_ce.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ObjectsAlt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_ae.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AmpleRingFiniteSt
import Definitions.hex_03.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAmpleByFiniteMapOfFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_pow_mul_mem_16b4ae54268b (A : Subalgebra S Ω) {m : ℕ} (e : Fin m → Ω) (he : ∀ j, e j ∈ A)
    (hsum : ∑ j, e j = 1) (z : Ω) (hz : ∀ j, ∃ M : ℕ, e j ^ M * z ∈ A) : z ∈ A := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_of_pow_mul_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_pow_mul_mem_16b4ae54268b
