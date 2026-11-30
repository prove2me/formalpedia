-- Prove2me | Theorems.hex_99.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagLineCoord_flag_810cfc39ee3e
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_flagLineCoord_flag_810cfc39ee3e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:54:53.540543+00:00
-- url     : https://prove2.me/theorems/990c94db-eb37-4804-a798-d7f8807018e0
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR flag Line Coord flag 810cfc39ee3e: P2 M Ground Theory Heights  Heights Numbers DVR flag Line Coord flag 810cfc39ee3e
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR flag Line Coord flag 810cfc39ee3e construction uses the P2 M Ground Theory Heights  Heights Numbers DVR flag Line Coord flag 810cfc39ee3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L189-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L189-L209

import Mathlib
import Definitions.hex_fd.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCut
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial GenericProjClosureDivisor
noncomputable section
variable {Ω : Type*} [Field Ω] {N : ℕ} {E : Type*} [AddCommGroup E] [Module Ω E] {Φ : Type*} [Field Φ]
  [Algebra Ω Φ]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_flagLineCoord_flag_810cfc39ee3e (w w' e : Module.Basis (Fin N) Ω E)
    (hsame : ∀ i j : Fin N, i < j → w.repr (w' i) j = 0) (t : Fin N → Φ) (k : ℕ) (hk : k < N) :
    flagLineCoord w w e t (k + 1) ⟨k, hk⟩ =
      algebraMap Ω Φ (w.repr (w' ⟨k, hk⟩) ⟨k, hk⟩) * flagLineCoord w' w e t (k + 1) ⟨k, hk⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«flagLineCoord_flag» := P2M_GroundTheory_Heights__Heights_NumbersDVR_flagLineCoord_flag_810cfc39ee3e
