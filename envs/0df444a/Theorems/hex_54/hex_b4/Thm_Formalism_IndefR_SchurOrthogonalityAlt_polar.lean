-- Prove2me | Theorems.hex_54.hex_b4.Thm_Formalism_IndefR_SchurOrthogonalityAlt_polar
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.polar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:13:27.974696+00:00
-- url     : https://prove2.me/theorems/54b4c1d4-48db-4e65-8979-85baf9a6fa15
-- title:
--   Schur Orthogonality Alt: polar
-- statement:
--   The Schur Orthogonality Alt construction uses the polar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SchurOrthogonality.lean#L20-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SchurOrthogonality.lean#L20-L37

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_d1.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_SchurClosable
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_00.hex_20.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SchurClosable
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology
open scoped InnerProductSpace ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.SchurOrthogonalityAlt.polar {X H' : Type*} [AddCommGroup X] [Module ℂ X] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (A₁ A₂ : X →ₗ[ℂ] H') (ip : X → X → ℂ)
    (h : ∀ a b : ℂ, ∃ c : ℝ, ∀ x y, ⟪(a • A₁ + b • A₂) x, (a • A₁ + b • A₂) y⟫_ℂ = (c : ℂ) * ip x y) :
    ∃ c : ℂ, ∀ x y, ⟪A₁ x, A₂ y⟫_ℂ = c * ip x y := by sorry
