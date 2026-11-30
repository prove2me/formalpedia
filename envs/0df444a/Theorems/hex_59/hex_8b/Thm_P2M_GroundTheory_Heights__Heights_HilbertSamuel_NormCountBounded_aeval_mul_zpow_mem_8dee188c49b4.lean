-- Prove2me | Theorems.hex_59.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_aeval_mul_zpow_mem_8dee188c49b4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_aeval_mul_zpow_mem_8dee188c49b4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:21:36.197897+00:00
-- url     : https://prove2.me/theorems/598b569d-9842-4611-9f49-d0db958dd172
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded aeval mul zpow mem 8dee188c49b4: P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded aeval mul zpow mem 8dee188c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded aeval mul zpow mem 8dee188c49b4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded aeval mul zpow mem 8dee188c49b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharacterNondegenerate.lean#L25-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharacterNondegenerate.lean#L25-L44

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e1.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalCoordinates
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.NormCountBounded
variable {Ω : Type} [Field Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_aeval_mul_zpow_mem_8dee188c49b4 (x : Ix κ → Ω) (c : κ) {τ : ℕ} {g : MRing (GlobalTheory κ)}
    (hg : IsMultiHomog g (fun _ => τ)) :
    aeval x g * x ⟨(), c⟩ ^ (-(τ : ℤ)) ∈ chartRingZ (ι := GlobalTheory κ) x (fun _ => c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NormCountBounded».«aeval_mul_zpow_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_aeval_mul_zpow_mem_8dee188c49b4
