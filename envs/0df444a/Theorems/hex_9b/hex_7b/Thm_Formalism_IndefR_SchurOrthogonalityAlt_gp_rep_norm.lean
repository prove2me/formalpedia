-- Prove2me | Theorems.hex_9b.hex_7b.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_rep_norm
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.gp_rep_norm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:36:53.093763+00:00
-- url     : https://prove2.me/theorems/9b7b4c76-0f78-59c0-94c1-73158b9dbaa3
-- title:
--   Schur Orthogonality Alt: gp rep norm
-- statement:
--   The Schur Orthogonality Alt construction uses the gp rep norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L118-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L118-L120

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.gp_rep_norm (M : DSModel V S) (τ : D.what₂.Tau) {a : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (ha : a ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) (x : M.H τ) : ‖M.rep τ a x‖ = ‖x‖ := by sorry
