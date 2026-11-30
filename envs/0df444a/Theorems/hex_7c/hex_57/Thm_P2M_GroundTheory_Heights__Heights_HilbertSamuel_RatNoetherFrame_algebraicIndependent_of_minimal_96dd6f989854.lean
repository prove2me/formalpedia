-- Prove2me | Theorems.hex_7c.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_algebraicIndependent_of_minimal_96dd6f989854
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_algebraicIndependent_of_minimal_96dd6f989854
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:23:50.713462+00:00
-- url     : https://prove2.me/theorems/7c5797bc-0c09-512a-af85-3006bcd279d9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame algebraic Independent of minimal 96dd6f989854: P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame algebraic Indep
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame algebraic Independent of minimal 96dd6f989854 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rat Noether Frame algebraic Independent of minimal 96dd6f989854 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRatNoetherFrame.lean#L36-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRatNoetherFrame.lean#L36-L53

import Mathlib
import Definitions.hex_8e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatNoetherFrame
import Definitions.hex_e8.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodA
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_0b.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodE
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_2e.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatNoetherFrame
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
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R] {J : Type*} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_algebraicIndependent_of_minimal_96dd6f989854 [Infinite k] (hinj : Function.Injective (algebraMap k R))
    (v : J → R) : ∀ (r : ℕ) (L : Fin r → J → k), (∀ t, IntOver k (forms v L) (v t)) →
      (∀ r' < r, ∀ L' : Fin r' → J → k, ¬ ∀ t, IntOver k (forms v L') (v t)) →
      AlgebraicIndependent k (forms v L)
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RatNoetherFrame».«algebraicIndependent_of_minimal» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_algebraicIndependent_of_minimal_96dd6f989854
