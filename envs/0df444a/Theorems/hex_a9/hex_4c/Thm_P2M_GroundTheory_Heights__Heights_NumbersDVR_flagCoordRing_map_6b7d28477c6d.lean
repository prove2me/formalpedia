-- Prove2me | Theorems.hex_a9.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagCoordRing_map_6b7d28477c6d
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_flagCoordRing_map_6b7d28477c6d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:16:47.38116+00:00
-- url     : https://prove2.me/theorems/a94ce163-9ccb-5110-9b4e-28feec2c691f
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR flag Coord Ring map 6b7d28477c6d: P2 M Ground Theory Heights  Heights Numbers DVR flag Coord Ring map 6b7d28477c6d
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR flag Coord Ring map 6b7d28477c6d construction uses the P2 M Ground Theory Heights  Heights Numbers DVR flag Coord Ring map 6b7d28477c6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutSpecialize.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutSpecialize.lean#L28-L32

import Mathlib
import Definitions.hex_7a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutSpecialize
import Definitions.hex_0f.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTruncSpecialize
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Definitions.hex_93.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutSpecialize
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {K : Type*} {ι : K → Type} {Ω : Type*} [Field Ω] {N M M' : ℕ} {E : Type*} [AddCommGroup E]
  [Module Ω E]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_flagCoordRing_map_6b7d28477c6d {B B' : Type*} [CommRing B] [Algebra Ω B] [CommRing B'] [Algebra Ω B']
    (g : B →ₐ[Ω] B') (w e : Module.Basis (Fin N) Ω E) (u : Fin N → B) (k : ℕ) :
    g ∘ flagCoordRing w e u k = flagCoordRing w e (g ∘ u) k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«flagCoordRing_map» := P2M_GroundTheory_Heights__Heights_NumbersDVR_flagCoordRing_map_6b7d28477c6d
