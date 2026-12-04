-- Prove2me | Theorems.hex_65.hex_26.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_ssnStar_entry
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.ssnStar_entry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:55:35.533313+00:00
-- url     : https://prove2.me/theorems/65261522-b274-5af9-9dd5-e31d45c1e9d9
-- title:
--   SSn: ssn Star entry
-- statement:
--   The SSn construction uses the ssn Star entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddSSn.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABddSSn.lean#L91-L95

import Definitions.hex_d0.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddOp
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open scoped ComplexConjugate Matrix
noncomputable section
variable (P : M.Par)

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.ssnStar_entry {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (l : ℕ)
    (ρ π : M.Ty P) :
    (star (L.Drb * L.Dri * SS P (DQ P) l)) ρ π =
      (DQ P).fnP (cjD P (ssnB P l π ρ)) (cjD P (cjD P (ssnB P l π ρ))) := by sorry
