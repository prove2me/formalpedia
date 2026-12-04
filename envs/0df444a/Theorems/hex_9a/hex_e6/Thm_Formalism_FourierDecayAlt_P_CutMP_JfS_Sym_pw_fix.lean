-- Prove2me | Theorems.hex_9a.hex_e6.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_pw_fix
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.pw_fix
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:37:36.757245+00:00
-- url     : https://prove2.me/theorems/9ae68bef-bbaf-5919-a41b-55ff3bb5b5fd
-- title:
--   Sym: pw fix
-- statement:
--   The Sym construction uses the pw fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSSymbolLevi.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJfSSymbolLevi.lean#L20-L25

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

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.pw_fix {u : Fin (2 * r + k + 1) → ℂ} (hu : inWb k r u) : diagonal (pw (k := k) (r := r)) *ᵥ u = u := by sorry
