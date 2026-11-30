-- Prove2me | Theorems.hex_a3.hex_20.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEigA_anisotropic_index_injective
-- name    : Formalism.FourierDecayAlt.P.CutMP.InvEigA.anisotropic_index_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:14:21.823329+00:00
-- url     : https://prove2.me/theorems/a32012db-91df-43fb-9d8e-2a7d1bc085be
-- title:
--   Inv Eig A: anisotropic index injective
-- statement:
--   The Inv Eig A construction uses the anisotropic index injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEigA.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEigA.lean#L16-L17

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

theorem Formalism.FourierDecayAlt.P.CutMP.InvEigA.anisotropic_index_injective : Function.Injective (e0A k r) := by sorry
