-- Prove2me | Theorems.hex_60.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_mem_formIdeal_80a902cf386a
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_mem_formIdeal_80a902cf386a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:43.265003+00:00
-- url     : https://prove2.me/theorems/604e2b7c-b05c-51b1-932d-805ddf28b054
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Surjective mem form Ideal 80a902cf386a: P2 M Ground Theory Heights  Heights Vertical Point Surjective mem form Ideal 80a902cf386a
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Surjective mem form Ideal 80a902cf386a construction uses the P2 M Ground Theory Heights  Heights Vertical Point Surjective mem form Ideal 80a902cf386a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L137-L140

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_53.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointSurj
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointSurjective
variable {T : Type} [Fintype T]
variable {K' : Type} [Field K']

theorem P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_mem_formIdeal_80a902cf386a {y : (Σ _ : Unit, T) → K'} {t : T} {ht : y ⟨(), t⟩ ≠ 0}
    {Q : Ideal (MRing (fun _ : Unit => T))} {c : curveRing y} :
    c ∈ formIdeal y t ht Q ↔ c ∈ formSet y t Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointSurjective».«mem_formIdeal» := P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_mem_formIdeal_80a902cf386a
