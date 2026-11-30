-- Prove2me | Theorems.hex_a0.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_charZero_of_isHorizontal_8135103e5e8a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_charZero_of_isHorizontal_8135103e5e8a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:27:03.698136+00:00
-- url     : https://prove2.me/theorems/a05d7c93-2293-5e69-8399-e8bd53a40526
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel char Zero of is Horizontal 8135103e5e8a: P2 M Ground Theory Heights  Heights Hilbert Samuel char Zero of is Horizontal 8135103e5e8a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel char Zero of is Horizontal 8135103e5e8a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel char Zero of is Horizontal 8135103e5e8a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharZeroOfIsHorizontal.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharZeroOfIsHorizontal.lean#L12-L21

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_04.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelTrivLine
import Definitions.hex_f1.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharZeroOfIsHorizontal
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_charZero_of_isHorizontal_8135103e5e8a {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    (y : (Σ k, ι k) → Ω) (h : IsHorizontal (mCoordIdeal y)) : CharZero Ω := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«charZero_of_isHorizontal» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_charZero_of_isHorizontal_8135103e5e8a
