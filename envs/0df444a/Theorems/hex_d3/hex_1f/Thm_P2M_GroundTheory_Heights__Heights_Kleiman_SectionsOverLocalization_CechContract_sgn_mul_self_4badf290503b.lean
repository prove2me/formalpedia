-- Prove2me | Theorems.hex_d3.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_sgn_mul_self_4badf290503b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_sgn_mul_self_4badf290503b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:30:56.503167+00:00
-- url     : https://prove2.me/theorems/d31f7bc1-1eef-5fae-ae34-11009b95664c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract sgn mul self 4badf290503b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract sgn
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract sgn mul self 4badf290503b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract sgn mul self 4badf290503b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SgnSingleton.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SgnSingleton.lean#L21-L23

import Mathlib
import Definitions.hex_0d.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerBis
import Definitions.hex_cd.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SgnSingleton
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
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechContract
variable {n : ℕ} {M : Type*} [AddCommGroup M]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_sgn_mul_self_4badf290503b (J : Finset (Fin n)) (j : Fin n) : Kleiman.Cech.sgn J j * Kleiman.Cech.sgn J j = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechContract».«sgn_mul_self» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_sgn_mul_self_4badf290503b
