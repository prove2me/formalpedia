-- Prove2me | Theorems.hex_69.hex_45.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_Tr_rep_inv_r
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.Tr.rep_inv_r
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:29:42.44797+00:00
-- url     : https://prove2.me/theorems/6945f6e9-6c5c-5289-9501-8d04959730ad
-- title:
--   Tr: rep inv r
-- statement:
--   The Tr construction uses the rep inv r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRTransfer.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRTransfer.lean#L72-L76

import Definitions.hex_0f.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPolyRadialCut
import Definitions.hex_49.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSPointwise
import Definitions.hex_38.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapNrmW
import Definitions.hex_7c.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJATCDtrSIo
import Definitions.hex_f0.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.Tr
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.Tr.rep_inv_r {π : B.Mat k r → (Wp →L[ℂ] Wp)} (hπ : IsCRepOn (UWset k r z) π) {h : B.Mat k r}
    (hh : h ∈ UWset k r z) (y : Wp) : π h (π h⁻¹ y) = y := by sorry
