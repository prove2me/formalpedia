-- Prove2me | Theorems.hex_80.hex_5d.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_cont_apply
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.gp_cont_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:36:47.684004+00:00
-- url     : https://prove2.me/theorems/805d47db-a77d-5117-baeb-04fed34aa1a3
-- title:
--   Schur Orthogonality Alt: gp cont apply
-- statement:
--   The Schur Orthogonality Alt construction uses the gp cont apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L698-L716
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L698-L716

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.gp_cont_apply (M : DSModel V S) (τ : D.what₂.Tau) {F : PI.UpqRep.UJ (M.ε τ) → M.H τ}
    (hF : Continuous F) : Continuous fun h => M.σ τ (PI.UpqRep.umat h) (F h) := by sorry
