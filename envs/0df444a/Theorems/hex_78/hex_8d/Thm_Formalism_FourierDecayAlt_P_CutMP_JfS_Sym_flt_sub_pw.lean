-- Prove2me | Theorems.hex_78.hex_8d.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_flt_sub_pw
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.flt_sub_pw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:37:15.798297+00:00
-- url     : https://prove2.me/theorems/788d2c4b-b7bf-59d0-95b2-4d3b5157c73c
-- title:
--   Sym: flt sub pw
-- statement:
--   The Sym construction uses the flt sub pw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSSymbolLevi.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSSymbolLevi.lean#L40-L47

import Definitions.hex_22.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FltZeroEq
import Definitions.hex_b3.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymbolLevi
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

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.flt_sub_pw (x : Fin (2 * r + k + 1) → ℂ) (hx : ∀ b : Fin r, x (esI k r b) = 0) :
    Flt r (x - diagonal (pw (k := k) (r := r)) *ᵥ x) := by sorry
