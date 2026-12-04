-- Prove2me | Theorems.hex_b0.hex_14.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_flt_bvec
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.flt_bvec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:50:42.446612+00:00
-- url     : https://prove2.me/theorems/b014f73f-85ed-555d-be5b-49164ce7fd62
-- title:
--   Sym: flt bvec
-- statement:
--   The Sym construction uses the flt bvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FltZeroEq.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FltZeroEq.lean#L49-L52

import Definitions.hex_ce.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermSumRight
import Definitions.hex_22.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FltZeroEq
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

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.flt_bvec (a : ℕ) (c : Fin r) (hc : c.val < a) : Flt (k := k) a (bvec (eI k r c)) := by sorry
