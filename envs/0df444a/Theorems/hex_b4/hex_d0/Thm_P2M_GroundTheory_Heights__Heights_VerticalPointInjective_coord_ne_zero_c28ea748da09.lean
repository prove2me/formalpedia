-- Prove2me | Theorems.hex_b4.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointInjective_coord_ne_zero_c28ea748da09
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointInjective_coord_ne_zero_c28ea748da09
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:44:17.092735+00:00
-- url     : https://prove2.me/theorems/b4d0db50-bcc7-49e3-a6eb-2cfff641e8cd
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Injective coord ne zero c28ea748da09: P2 M Ground Theory Heights  Heights Vertical Point Injective coord ne zero c28ea748da09
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Injective coord ne zero c28ea748da09 construction uses the P2 M Ground Theory Heights  Heights Vertical Point Injective coord ne zero c28ea748da09 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointInj.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointInj.lean#L13-L17

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_a0.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
open GroundTheory.Heights₂.Heights.VerticalPointInjective

theorem P2M_GroundTheory_Heights__Heights_VerticalPointInjective_coord_ne_zero_c28ea748da09 {T : Type} [Fintype T] {K' : Type} [Field K'] (y : (Σ _ : Unit, T) → K') (t : T)
    (ht : (X ⟨(), t⟩ : MRing (fun _ : Unit => T)) ∉ mCoordIdeal y) : y ⟨(), t⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointInjective».«coord_ne_zero» := P2M_GroundTheory_Heights__Heights_VerticalPointInjective_coord_ne_zero_c28ea748da09
