-- Prove2me | Theorems.hex_4a.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseMonoBasis_linearIndependent_mono_2c0f31fb506e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseMonoBasis_linearIndependent_mono_2c0f31fb506e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:27:53.409133+00:00
-- url     : https://prove2.me/theorems/4a7bf5f0-8119-5422-b12a-8a8bc73f163e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Mono Basis linear Independent mono 2c0f31fb506e: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Mono Basis linear Independent m
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Mono Basis linear Independent mono 2c0f31fb506e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Mono Basis linear Independent mono 2c0f31fb506e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseMonoBasis.lean#L26-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseMonoBasis.lean#L26-L43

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseMonoBasis_linearIndependent_mono_2c0f31fb506e (D N : ℕ) :
    LinearIndependent ℤ (fun k : Fin (Finset.Nat.antidiagonalTuple (D + 1) N).card =>
      ∏ i, Veronese.t D i ^ adtEnum D N k i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseMonoBasis».«linearIndependent_mono» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseMonoBasis_linearIndependent_mono_2c0f31fb506e
