-- Prove2me | Theorems.hex_b0.hex_a9.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_sob_rep
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.gp_sob_rep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:36:53.038745+00:00
-- url     : https://prove2.me/theorems/b0a93981-2f5f-59e6-b32d-461549719a04
-- title:
--   Schur Orthogonality Alt: gp sob rep
-- statement:
--   The Schur Orthogonality Alt construction uses the gp sob rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L355-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L355-L403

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.gp_sob_rep (M : DSModel V S) (τ : D.what₂.Tau) {ℓ : M.H τ →ₗ[ℂ] ℂ}
    (hℓ : Sobolev₂ (lieAt V τ) (M.rep τ) ℓ) :
    ∃ (L : List (List (Matrix (Fin V.rank) (Fin V.rank) ℂ))) (_ : ∀ l ∈ L, ∀ X ∈ l, X ∈ lieAt V τ)
      (g : (Fin L.length → M.H τ) →L[ℂ] ℂ), ∀ v, SmoothVec (lieAt V τ) (M.rep τ) v →
        ℓ v = g (fun i => (L.get i).foldr (dRep (M.rep τ)) v) := by sorry
