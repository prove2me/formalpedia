-- Prove2me | Theorems.hex_75.hex_ab.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_sv_sum
-- name    : Formalism.IndefR.SchurOrthogonalityAlt.gp_sv_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:36:53.03216+00:00
-- url     : https://prove2.me/theorems/75ab08c5-90d4-5e7d-bf20-04cc834f4514
-- title:
--   Schur Orthogonality Alt: gp sv sum
-- statement:
--   The Schur Orthogonality Alt construction uses the gp sv sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L580-L589
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean#L580-L589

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

theorem Formalism.IndefR.SchurOrthogonalityAlt.gp_sv_sum {M : DSModel V S} {τ : D.what₂.Tau} {ι : Type*} (s : Finset ι) (c : ι → ℂ) (x : ι → M.H τ)
    (hx : ∀ i, SmoothVec (lieAt V τ) (M.rep τ) (x i)) :
    SmoothVec (lieAt V τ) (M.rep τ) (∑ i ∈ s, c i • x i) := by sorry
