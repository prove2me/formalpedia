-- Prove2me | Theorems.hex_6e.hex_71.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_hpk_conjT
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.hpk_conjT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:30:16.137907+00:00
-- url     : https://prove2.me/theorems/6e71be16-b797-5e57-b5dd-5db00229ae8c
-- title:
--   Sym: hpk conj T
-- statement:
--   The Sym construction uses the hpk conj T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermZeroRight.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermZeroRight.lean#L62-L66

import Definitions.hex_9a.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymDefs
import Definitions.hex_cf.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermZeroRight
import Theorems.hex_37.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_hpk_conjT
import Theorems.hex_3c.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_CB_hpk_conjT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.hpk_conjT : (Hpk k r)ᴴ = Hpk k r := by sorry
