-- Prove2me | Theorems.hex_81.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseMonoBasis_mono_mem_sec_da037dfb602d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseMonoBasis_mono_mem_sec_da037dfb602d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:27:28.768575+00:00
-- url     : https://prove2.me/theorems/81a099b3-79bf-582b-afb2-14a9be7b0b89
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Mono Basis mono mem sec da037dfb602d: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Mono Basis mono mem sec da037dfb602d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Mono Basis mono mem sec da037dfb602d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Mono Basis mono mem sec da037dfb602d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseMonoBasis.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseMonoBasis.lean#L19-L24

import Mathlib
import Definitions.hex_9b.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsVeroneseChiParts
import Definitions.hex_ba.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGenDeg
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_56.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseMonoBasis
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseMonoBasis

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseMonoBasis_mono_mem_sec_da037dfb602d (D n : ℕ) (k : Fin (Finset.Nat.antidiagonalTuple (D + 1) (2 * n)).card) :
    (∏ i, Veronese.t D i ^ adtEnum D (2 * n) k i) ∈ sec ℤ (Veronese.x D) n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseMonoBasis».«mono_mem_sec» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseMonoBasis_mono_mem_sec_da037dfb602d
