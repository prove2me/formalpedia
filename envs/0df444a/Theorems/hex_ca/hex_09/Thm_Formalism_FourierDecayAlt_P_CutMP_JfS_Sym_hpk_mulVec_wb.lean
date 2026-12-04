-- Prove2me | Theorems.hex_ca.hex_09.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_hpk_mulVec_wb
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.hpk_mulVec_wb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:23:18.102314+00:00
-- url     : https://prove2.me/theorems/ca0908d7-a738-55c0-86d7-5dddc7b06a3f
-- title:
--   Sym: hpk mul Vec wb
-- statement:
--   The Sym construction uses the hpk mul Vec wb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermZeroOfTrace.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermZeroOfTrace.lean#L57-L63

import Definitions.hex_cf.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermZeroRight
import Definitions.hex_40.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermZeroOfTrace
import Theorems.hex_61.hex_61.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_hpk_mulVec_wb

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

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.hpk_mulVec_wb {u : Fin (2 * r + k + 1) → ℂ} (hu : inWb k r u) (i : Fin (2 * r + k + 1)) :
    (Hpk k r *ᵥ u) i = sg (k := k) (r := r) i * u i := by sorry
