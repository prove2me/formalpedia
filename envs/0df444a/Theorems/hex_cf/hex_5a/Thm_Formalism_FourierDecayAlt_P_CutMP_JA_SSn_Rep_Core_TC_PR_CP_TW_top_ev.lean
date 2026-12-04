-- Prove2me | Theorems.hex_cf.hex_5a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_TW_top_ev
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.TW.top_ev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:48:15.029119+00:00
-- url     : https://prove2.me/theorems/cf5a24b6-a994-54ab-8548-bc0c038f3d0f
-- title:
--   TW: top ev
-- statement:
--   The TW construction uses the top ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LowerUnipotentHasRepresentation.lean#L88-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LowerUnipotentHasRepresentation.lean#L88-L101

import Definitions.hex_a1.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCoreCut
import Definitions.hex_ae.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRDatumConst
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_77.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerUnipotentHasRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.TW
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Q.Mx k r)}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.TW.top_ev (hD : IsOpen D) (u : ℂ) (q : Ix k r × Ix k r) (L : FC k r) {F : Q.Mx k r → E}
    (hF : Q.SmoothLev k r (Fin.last r) D F) {h : Q.Mx k r → E} (hh : ∀ x ∈ Q.Glev k r (Fin.last r) ∩ D, h x = ev L F x)
    {x : Q.Mx k r} (hx : x ∈ Q.Glev k r (Fin.last r) ∩ D) :
    QuantumDeterminants.Top (Q.EH k r) u (pL k r q.1) (pL k r q.2) h x = ev (topL u q L) F x := by sorry
