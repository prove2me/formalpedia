-- Prove2me | Theorems.hex_57.hex_ce.Thm_Formalism_IndefR_SchurOrthogonalityAlt_prod_of_place
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.prod_of_place
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:10:29.531425+00:00
-- url     : https://prove2.me/theorems/57ce9c84-f330-5d0d-a6c6-fda4b7dacf1d
-- title:
--   Schur Orthogonality Alt: prod of place
-- statement:
--   The Schur Orthogonality Alt construction uses the prod of place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SchurOrthogonality.lean#L39-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SchurOrthogonality.lean#L39-L61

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.prod_of_place {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} (B : (∀ i, X i) → (∀ i, X i) → ℂ)
    (ip : ∀ i, X i → X i → ℂ)
    (h : ∀ i (v v' : ∀ i, X i), ∃ c : ℂ, ∀ x y, B (Function.update v i x) (Function.update v' i y) = c * ip i x y)
    (e : ∀ i, X i) (v v' : ∀ i, X i) :
    (∏ i, ip i (e i) (e i)) * B v v' = (∏ i, ip i (v i) (v' i)) * B e e := by sorry
