-- Prove2me | Theorems.hex_78.hex_1e.Thm_Formalism_IndefR_SchurOrthogonalityAlt_conj_lie
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.conj_lie
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:39:19.256298+00:00
-- url     : https://prove2.me/theorems/781e3ea6-12b9-59af-bd94-4f6193b4ee16
-- title:
--   Schur Orthogonality Alt: conj lie
-- statement:
--   The Schur Orthogonality Alt construction uses the conj lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L287-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DKerHasCompactSupport.lean#L287-L302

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.conj_lie (M : DSModel V S) (τ : D.what₂.Tau) {X : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hX : X ∈ lieAt V τ) :
    (M.fr τ * X * (M.fr τ)⁻¹)ᴴ * PI.UpqRep.Jm (M.ε τ) +
      PI.UpqRep.Jm (M.ε τ) * (M.fr τ * X * (M.fr τ)⁻¹) = 0 := by sorry
