-- Prove2me | Theorems.hex_7a.hex_20.Thm_Formalism_FourierDecayAlt_P_CutMP_site_vector_eq_tensor_product
-- name    : Formalism.FourierDecayAlt.P.CutMP.site_vector_eq_tensor_product
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:04:22.250055+00:00
-- url     : https://prove2.me/theorems/7a2030a2-d395-5e61-a6c1-e2bcae76d5d3
-- title:
--   Cut MP: site vector eq tensor product
-- statement:
--   The Cut MP construction uses the site vector eq tensor product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRModelV.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRModelV.lean#L10-L20

import Definitions.hex_f0.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapR
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_be.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRModelV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.site_vector_eq_tensor_product (P : M.Par) (L : R.LevelData (MA.A P (MA.DQ P)) P.r) (hL : MA.IsModelLevel P (MA.DQ P) L)
    (y : ℂ) (b : Fin 2) : Wd.v0 (MA.sites P (MA.DQ P)) y b = L.Tprod y b 0 := by sorry
