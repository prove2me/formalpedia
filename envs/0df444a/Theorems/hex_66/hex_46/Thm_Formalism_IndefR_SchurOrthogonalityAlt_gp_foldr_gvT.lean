-- Prove2me | Theorems.hex_66.hex_46.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_foldr_gvT
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.gp_foldr_gvT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:36:47.63472+00:00
-- url     : https://prove2.me/theorems/6646d33c-72f5-5991-88c5-dbc2360424c6
-- title:
--   Schur Orthogonality Alt: gp foldr gv T
-- statement:
--   The Schur Orthogonality Alt construction uses the gp foldr gv T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L468-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L468-L481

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.gp_foldr_gvT (hK : OrbitDerivCont) (M : DSModel V S) (τ : D.what₂.Tau)
    {Φ : Matrix (Fin V.rank) (Fin V.rank) ℂ → ℂ} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) {w : M.H τ}
    (hw : SmoothVec (lieAt V τ) (M.rep τ) w) :
    ∀ l : List (Matrix (Fin V.rank) (Fin V.rank) ℂ), (∀ X ∈ l, X ∈ lieAt V τ) →
      l.foldr (dRep (M.rep τ)) (gvT M τ Φ w) =
        ∫ h, Φ (PI.UpqRep.umat h) • l.foldr (dRep (M.rep τ)) (M.σ τ (PI.UpqRep.umat h) w)
          ∂(PI.UpqRep.muG (M.ε τ))
  := by sorry
