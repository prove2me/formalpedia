-- Prove2me | Theorems.hex_91.hex_89.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_ipA_add_right
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.ipA_add_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:34:28.365127+00:00
-- url     : https://prove2.me/theorems/918913e2-968f-5fdd-9dd9-9ae8502fa840
-- title:
--   SA: ip A add right
-- statement:
--   The SA construction uses the ip A add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOp2.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAStarOp2.lean#L71-L78

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_e3.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutAsm
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Theorems.hex_c2.hex_25.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ipA_add_right
import Theorems.hex_a5.hex_7f.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_ipA_add_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
noncomputable section
variable {P : M.Par}
open Formalism.FourierDecayAlt.P.MAx2.Adj

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.ipA_add_right (u X Y : M.Ty P → MA.SmQ P.r P.TT) (hX : ∀ π, X π ∈ MA.Test P.r P.TT)
    (hY : ∀ π, Y π ∈ MA.Test P.r P.TT) : MA.ipA P u (X + Y) = MA.ipA P u X + MA.ipA P u Y := by sorry
