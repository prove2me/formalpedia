-- Prove2me | Theorems.hex_84.hex_84.Thm_Formalism_IndefR_SchurOrthogonalityAlt_rep_conj_back
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.rep_conj_back
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:39:47.104497+00:00
-- url     : https://prove2.me/theorems/8484815c-a9b9-5658-bed5-ccb5978550ac
-- title:
--   Schur Orthogonality Alt: rep conj back
-- statement:
--   The Schur Orthogonality Alt construction uses the rep conj back property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L394-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L394-L400

import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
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

theorem Formalism.IndefR.SchurOrthogonalityAlt.rep_conj_back (M : DSModel V S) (τ : D.what₂.Tau) (h : PI.UpqRep.UJ (M.ε τ)) :
    M.rep τ ((M.fr τ)⁻¹ * PI.UpqRep.umat h * M.fr τ) = M.σ τ (PI.UpqRep.umat h) := by sorry
