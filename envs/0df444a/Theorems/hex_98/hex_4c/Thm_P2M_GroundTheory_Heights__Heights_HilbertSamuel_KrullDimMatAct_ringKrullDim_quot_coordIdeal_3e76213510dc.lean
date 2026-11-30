-- Prove2me | Theorems.hex_98.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_ringKrullDim_quot_coordIdeal_3e76213510dc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_ringKrullDim_quot_coordIdeal_3e76213510dc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:23:45.024381+00:00
-- url     : https://prove2.me/theorems/984c5e30-ec81-515e-9469-d2d2134e3473
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Krull Dim Mat Act ring Krull Dim quot coord Ideal 3e76213510dc: P2 M Ground Theory Heights  Heights Hilbert Samuel Krull Dim Mat Act ring Krull Dim q
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Krull Dim Mat Act ring Krull Dim quot coord Ideal 3e76213510dc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Krull Dim Mat Act ring Krull Dim quot coord Ideal 3e76213510dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKrullDimMatAct.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKrullDimMatAct.lean#L43-L52

import Mathlib
import Definitions.hex_24.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKrullDimMatAct
import Definitions.hex_c2.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsAlgebraicAdjoinRangeIff
import Definitions.hex_de.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStA
import Definitions.hex_ae.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKrullDimMatAct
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.KrullDimMatAct
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_ringKrullDim_quot_coordIdeal_3e76213510dc (x : J → Ω) :
    ∃ s : ℕ, Algebra.trdeg ℚ (coneAdjoinQ x) = s ∧
      ringKrullDim (MvPolynomial J ℤ ⧸ coordIdeal ℤ x) = (s : WithBot ℕ∞) + 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KrullDimMatAct».«ringKrullDim_quot_coordIdeal» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_ringKrullDim_quot_coordIdeal_3e76213510dc
