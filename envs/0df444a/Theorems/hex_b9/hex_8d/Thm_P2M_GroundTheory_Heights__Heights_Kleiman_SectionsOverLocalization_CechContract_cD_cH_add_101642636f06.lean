-- Prove2me | Theorems.hex_b9.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_cD_cH_add_101642636f06
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_cD_cH_add_101642636f06
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:31:03.492863+00:00
-- url     : https://prove2.me/theorems/b98dfd0d-2996-5847-980e-6948461b6520
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract c D c H add 101642636f06: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract c D
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract c D c H add 101642636f06 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Contract c D c H add 101642636f06 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SgnSingleton.lean#L34-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SgnSingleton.lean#L34-L72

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_cD_cH_add_101642636f06 (j₀ : Fin n) (f : Finset (Fin n) → M) (J : Finset (Fin n)) :
    cD (cH j₀ f) J + cH j₀ (cD f) J = f J := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechContract».«cD_cH_add» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechContract_cD_cH_add_101642636f06
