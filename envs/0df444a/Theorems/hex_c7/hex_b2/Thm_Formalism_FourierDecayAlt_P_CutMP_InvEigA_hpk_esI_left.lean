-- Prove2me | Theorems.hex_c7.hex_b2.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEigA_hpk_esI_left
-- name    : Formalism.FourierDecayAlt.P.CutMP.InvEigA.hpk_esI_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:01:42.571243+00:00
-- url     : https://prove2.me/theorems/c7b289d0-a9a8-5ab0-a398-1faf69d5cd0c
-- title:
--   Inv Eig A: hpk es I left
-- statement:
--   The Inv Eig A construction uses the hpk es I left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEigA.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEigA.lean#L30-L35

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Definitions.hex_d2.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEigA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.InvEigA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.InvEigA.hpk_esI_left (a : Fin r) (x : Fin (2 * r + k + 1)) :
    Hpk k r (esI k r a) x = if x = eI k r a then 1 else 0 := by sorry
