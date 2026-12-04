-- Prove2me | Theorems.hex_5b.hex_25.Thm_Formalism_FourierDecayAlt_P_CutBP_nf_isPolyDeg_pow
-- name    : Formalism.FourierDecayAlt.P.CutBP.nf_isPolyDeg_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:44:29.57293+00:00
-- url     : https://prove2.me/theorems/5b25cc9c-f399-573f-af45-6941f97b849f
-- title:
--   Cut BP: nf is Poly Deg pow
-- statement:
--   The Cut BP construction uses the nf is Poly Deg pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopDomEmpty.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopDomEmpty.lean#L48-L56

import Definitions.hex_21.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomPtw
import Definitions.hex_64.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatPolyOK
import Definitions.hex_45.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TriangleInequalityAtPlace
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_ad.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.nf_isPolyDeg_pow {N κ : ℕ} {c : Matrix (Fin N) (Fin N) ℂ → ℂ} (hc : U.IsPolyDeg κ c) (e : ℕ) :
    U.IsPolyDeg (κ * e) (fun g => c g ^ e) := by sorry
