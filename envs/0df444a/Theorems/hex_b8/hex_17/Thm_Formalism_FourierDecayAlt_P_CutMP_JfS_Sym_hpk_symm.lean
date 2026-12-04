-- Prove2me | Theorems.hex_b8.hex_17.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_hpk_symm
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.hpk_symm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:30:05.458102+00:00
-- url     : https://prove2.me/theorems/b8173fbb-4f65-54ac-9fdd-6c06a5ddee46
-- title:
--   Sym: hpk symm
-- statement:
--   The Sym construction uses the hpk symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSSymExp.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSSymExp.lean#L56-L63

import Definitions.hex_9a.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymDefs
import Definitions.hex_e0.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymExp
import Theorems.hex_25.hex_92.Thm_Formalism_FourierDecayAlt_P_Qx3_hpk_symm
import Theorems.hex_1a.hex_52.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_hpk_symm
import Theorems.hex_15.hex_d0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_hpk_symm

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.hpk_symm (i j : Fin (2 * r + k + 1)) : Hpk k r i j = Hpk k r j i := by sorry
