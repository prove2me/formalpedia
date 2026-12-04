-- Prove2me | Theorems.hex_8b.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_flt_decomp
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.flt_decomp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:44:23.432744+00:00
-- url     : https://prove2.me/theorems/8b0722bc-619e-5219-a0ec-87d2e2dc8179
-- title:
--   Sym: flt decomp
-- statement:
--   The Sym construction uses the flt decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermSumRight.lean#L31-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermSumRight.lean#L31-L49

import Definitions.hex_57.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymbolW
import Definitions.hex_ce.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermSumRight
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

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.flt_decomp (a : ℕ) (ha : a ≤ r) (y : Fin (2 * r + k + 1) → ℂ) (hy : Flt a y) :
    y = ∑ j : Fin a, y (eI k r ⟨j.val, by omega⟩) • bvec (eI k r ⟨j.val, by omega⟩) := by sorry
