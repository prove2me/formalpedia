-- Prove2me | Theorems.hex_bc.hex_95.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_foldr_sum
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.gp_foldr_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:36:47.440935+00:00
-- url     : https://prove2.me/theorems/bc952112-152e-593d-900f-ed8cc0c616d5
-- title:
--   Schur Orthogonality Alt: gp foldr sum
-- statement:
--   The Schur Orthogonality Alt construction uses the gp foldr sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L591-L602
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L591-L602

import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}

theorem Formalism.IndefR.SchurOrthogonalityAlt.gp_foldr_sum {M : DSModel V S} {τ : D.what₂.Tau} (l : List (Matrix (Fin V.rank) (Fin V.rank) ℂ))
    (hl : ∀ X ∈ l, X ∈ lieAt V τ) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (x : ι → M.H τ)
    (hx : ∀ i, SmoothVec (lieAt V τ) (M.rep τ) (x i)) :
    l.foldr (dRep (M.rep τ)) (∑ i ∈ s, c i • x i) = ∑ i ∈ s, c i • l.foldr (dRep (M.rep τ)) (x i) := by sorry
