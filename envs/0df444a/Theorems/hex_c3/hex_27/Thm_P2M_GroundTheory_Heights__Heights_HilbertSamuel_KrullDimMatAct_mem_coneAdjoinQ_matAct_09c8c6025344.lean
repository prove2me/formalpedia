-- Prove2me | Theorems.hex_c3.hex_27.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_mem_coneAdjoinQ_matAct_09c8c6025344
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_mem_coneAdjoinQ_matAct_09c8c6025344
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:23:41.738903+00:00
-- url     : https://prove2.me/theorems/c32754cf-013f-55f4-86fd-88f77ec257b2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Krull Dim Mat Act mem cone Adjoin Q mat Act 09c8c6025344: P2 M Ground Theory Heights  Heights Hilbert Samuel Krull Dim Mat Act mem cone Adjoin Q mat
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Krull Dim Mat Act mem cone Adjoin Q mat Act 09c8c6025344 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Krull Dim Mat Act mem cone Adjoin Q mat Act 09c8c6025344 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKrullDimMatAct.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKrullDimMatAct.lean#L20-L29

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_mem_coneAdjoinQ_matAct_09c8c6025344 (A : Matrix J J ℚ) (x : J → Ω) (i : J) :
    Polynomial.C (matAct A x i) * Polynomial.X ∈ coneAdjoinQ x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KrullDimMatAct».«mem_coneAdjoinQ_matAct» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_mem_coneAdjoinQ_matAct_09c8c6025344
